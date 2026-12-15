"""Check the checker: rigidity_check.py must reject 17 deliberate alterations of the certificate.

The alterations are made in memory only; the certificate file is never changed. After the first
test each altered input gets its own SHA-256 pin, so a rejection comes from the arithmetic, not
from the digest. Usage: python3 -I -B certificates/rigidity_negative.py [path/to/certificate]
"""
from pathlib import Path
from contextlib import redirect_stdout
import hashlib, io, json, signal, traceback
signal.alarm(45)
checker = Path(__file__).resolve().with_name('rigidity_check.py')
script = checker.read_text()
prefix, sep, body = script.partition('raw = path.read_bytes()')
if not sep:
    raise AssertionError("checker format changed")
env = {'__file__': str(checker)}
exec(prefix,env)
raw = env['path'].read_bytes()
digest = hashlib.sha256(raw).hexdigest()
if digest != env['expected']:
    raise AssertionError("wrong base certificate")
print("Checker SHA-256",hashlib.sha256(checker.read_bytes()).hexdigest())
print("Frozen base SHA-256",digest)
# Run unchanged checking code from the input digest test through the last identity.
# Pin each deliberately modified test input to its own digest after the first test.
# This isolates algebraic rejection from mere digest rejection.
body = '\n'*prefix.count('\n')+body
compiled = compile(body,str(checker),'exec')
def trial(label,alter,pin=True):
    data=json.loads(raw)
    alter(data)
    changed=json.dumps(data,sort_keys=True,separators=(',',':')).encode()
    sh=hashlib.sha256(changed).hexdigest()
    args=dict(env,raw=changed,expected=sh if pin else digest)
    try:
        with redirect_stdout(io.StringIO()):
            exec(compiled,args)
    except ArithmeticError as e:
        if str(e)!='certificate mismatch':
            raise
        line=traceback.extract_tb(e.__traceback__)[-2].lineno
        print(label,sh,"rejected at",script.splitlines()[line-1].strip())
    else:
        raise AssertionError("accepted "+label)
def change_q(data):
    data["q_real"][0]=str(int(data["q_real"][0])+1)
trial("digest",change_q,False)
trial("q_real",change_q)
for i in range(3):
    def alter_matrix(data):
        a=data['blocks'][i]['matrix_real'][0]
        a[0]=str(int(a[0])+1)
    def alter_kernel(data):
        a=data['blocks'][i]['kernel_real'][0]
        a[0]=str(int(a[0])+1)
    def alter_hermitian(data):
        a=data['blocks'][i]['matrix_s'][0]
        a[0]='1'
    def alter_congruence(data):
        for key in ('preconditioner_real','preconditioner_s'):
            for row in data['blocks'][i][key]:
                row[0]='0'
    for change in [alter_matrix,alter_kernel,alter_hermitian,alter_congruence]:
        trial(str(i)+'_'+change.__name__,change)
    def truncate_input(data):
        for key in ('preconditioner_real','preconditioner_s'):
            data['blocks'][i][key][-1].pop()
    trial(str(i)+'_truncated',truncate_input)
print("All 17 alterations rejected.")
