# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument; this folder is the
answer. Each report gives its verdict first, then what was read with its SHA-256, who read it, what was checked and
how, and what was not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Reader test 1](2026-12-15-ai-reader-test-1.md), 12-15 | first revision (`f59be8ac…`) | correct; 11 derivations requested, all written out |
| [Reader test 2](2026-12-15-ai-reader-test-2.md), 12-15 | second revision (`035f3ab0…`) | correct; 3 inferences requested, all written out |
| [Reader test 3](2026-12-15-ai-reader-test-3.md), 12-15 | third revision (`fb3aad12…`) | correct; nothing requested; changes C1–C24 and the Context paragraph checked |

Each test was a fresh GPT 6.1 Sol reader working from a frozen copy, with no part in writing the text. No human has
reviewed any revision.

Since reader test 3 the paper has changed only in its AI disclosure and model names, after the Comparator run; the
mathematics is unchanged ([disclosure-amendment.json](revisions/2026-12-15-disclosure-amendment.json)).

The audited revisions are kept byte for byte in `revisions/reader-{1,2,3}/`, each with a `manifest.json` giving the
SHA-256 of every file the reader received: TeX, PDF, bibliography, style, figure, change list and certificate. These
copies keep the disclosure each reader saw.

Supporting files: each reader's detailed findings and checks sit in a folder named after its review; reader 1's
folder also holds its arithmetic scripts. [revisions/changes.md](revisions/changes.md) lists the changes C1–C24
between revisions, with the four drafts it incorporated (`revisions/lower-*-details.md`), and
[repairs.md](revisions/repairs.md) maps each requested derivation to its change.
