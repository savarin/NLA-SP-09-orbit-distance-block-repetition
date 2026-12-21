# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument;
this folder is the answer.

One file per audit, named `<yyyy-mm-dd>-ai-<kind>[-<n>].md` after what was checked, not the tool that
ran it (`2026-12-13-ai-reader-test-1.md`). The kinds: `referee` (the written proof, line by line),
`mathematics-check` (every derivation of the paper), `reader-test` (a fresh reader of the paper),
`statement-review` (the Lean statement against the problem), `lean-review` (the Lean proof's structure)
and `records-audit` (the public records). A human audit uses `human` in place of `ai`. Anything else an
audit produced or read, such as parts, input lists or scripts, goes in a folder of the same name beside
it, `2026-12-13-ai-reader-test-1/`. Each audit says, in this order:

1. **Verdict**, in one line: correct, correct after fixes, or gap found.
2. **What was read**: the file, its revision and its SHA-256. If that revision is not a commit of
   this repository, keep a byte-for-byte copy in `revisions/`, so anyone can check the hash. A cited
   file that is someone else's is linked at a fixed commit instead; one that is lost, or must not be
   published, says so with its reason. Both go in a `| SHA-256 | File | Where |` table under
   `## Cited files kept elsewhere`, after this folder's other sections.
3. **Who**: the reviewer as the subject, by model or name ("GPT 6.1 Sol read…"), and whether they
   took any part in writing the text they checked.
4. **What was checked**, step by step, and how: by hand, numerically, or in Lean.
5. **What was not checked**, said plainly.

After the audits, list what changed in the paper since the last one, so that no audit is credited
with text it never read. A record kept in `revisions/` beside the copies, such as the author's notes on
what changed between readings or the list of files a reader was given, is listed under
`## Records kept with the revisions`, one line each: `` - `revisions/<file>`: what it is ``.

An example verdict line:

> Correct. Read `paper/preprint.tex` at `1b4fde1` (SHA-256 `3f2a…`); every step re-derived by hand;
> the remark in Section 3 not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Reader test 1](2026-12-15-ai-reader-test-1.md), 12-15 | first revision (`f59be8ac…`) | correct; 11 derivations requested, all written out |
| [Reader test 2](2026-12-15-ai-reader-test-2.md), 12-15 | second revision (`035f3ab0…`) | correct; 3 inferences requested, all written out |
| [Reader test 3](2026-12-15-ai-reader-test-3.md), 12-15 | third revision (`fb3aad12…`) | correct; nothing requested; changes C1–C24 and the Context paragraph checked |

Each test was a fresh GPT 6.1 Sol reader working from a frozen copy, with no part in writing the text. No human has
reviewed any revision.

The audited revisions are kept byte for byte in `revisions/reader-{1,2,3}/`, each with a `manifest.json` giving the
SHA-256 of every file the reader received: TeX, PDF, bibliography, style, figure, change list and certificate. These
copies keep the disclosure each reader saw.

Supporting files: each reader's detailed findings and checks sit in a folder named after its review; reader 1's
folder also holds its arithmetic scripts. [revisions/changes.md](revisions/changes.md) lists the changes C1–C24
between revisions, with the four drafts it incorporated (`revisions/lower-*-details.md`), and
[repairs.md](revisions/repairs.md) maps each requested derivation to its change.

## What changed since the last audit

Since reader test 3 the paper has changed only in its AI disclosure and model names, after the Comparator run; the
mathematics is unchanged ([disclosure-amendment.json](revisions/2026-12-15-disclosure-amendment.json)).

On 2026-12-19, paths only: the certificate folder `certificates/` became `support/`, and the paper names the new path
in two places (`paper.tex`, the certificate data and its format) and in one bibliography entry (`refs.bib`).

On 20 December 2026 the files `paper/paper.tex` and `paper/paper.pdf` became `paper/preprint.tex` and
`paper/preprint.pdf`, and page one's foot gained one line: "Preprint, 15 December 2026. Not peer reviewed." Audits
name the paper by its old file name.

## Records kept with the revisions

- `revisions/changes.md`: the author's list of the changes C1–C24 between the revisions the readers read
- `revisions/lower-energy-details.md`: a draft of change notes for Section 6 that `changes.md` incorporates
- `revisions/lower-gram-details.md`: a draft of change notes for Sections 4 and 6 that `changes.md` incorporates
- `revisions/lower-limit-details.md`: a draft of change notes for Section 6 that `changes.md` incorporates
- `revisions/lower-normalization-details.md`: a draft of change notes for Section 6 that `changes.md` incorporates
- `revisions/repairs.md`: the author's map from each derivation the first reader asked for to its change
- `revisions/2026-12-15-disclosure-amendment.json`: the record of the AI disclosure's correction after reader 3
- `revisions/reader-1/manifest.json`: the list of the files reader 1 was given, with their SHA-256
- `revisions/reader-2/manifest.json`: the list of the files reader 2 was given, with their SHA-256
- `revisions/reader-3/manifest.json`: the list of the files reader 3 was given, with their SHA-256
