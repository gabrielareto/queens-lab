# A348129 · Counts of independent queens

**Audit of an existing computation.** The contiguous candidate file adds only row 11. For rows 12–15, 18 entries still lack a second cell-level comparison. No submission is implied.

Let Q(k,n) count unordered placements of k mutually nonattacking queens on an ordinary n by n board. Distinct symmetric images count separately. [A348129](https://oeis.org/A348129) writes T(n,k) = Q(k,n) and flattens it at index n(n+1)/2 + k, including the empty board. The [OEIS snapshot of 26 December 2026](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A348/A348129.seq) ends at index 65.

- [b348129.txt](b348129.txt) contains indices 0 to 77. [extension.csv](extension.csv) gives the checks for all 70 indices 66 to 135. Its count field is blank for the 18 entries still lacking a separate cell-level comparison.
- Run `python3 verify.py` from this folder. It only reads data and checks identities. Use `--export` to regenerate the CSV.
- The [public source table](https://github.com/gabrielareto/q-queens-c9/blob/2b21652e95678fbaf63ab3a4abf4d217c3e48c72/records/placements.tsv) was matched row for row against the archived output. The old repository remains the canonical source for that calculation. The [complete input](checks/archived_triangle.txt) is included only as a test fixture to reproduce all checks on this already public table.

| Side | Added terms | Formula or diagonal | Different traversal | Same program rerun only | Aggregate checks only |
|---:|---:|---:|---:|---:|---:|
|11|12|10|2|0|0|
|12|13|10|0|3|0|
|13|14|10|0|0|4|
|14|15|10|0|0|5|
|15|16|10|0|0|6|

## Evidence for the numbers

The original computation was an exponential search. It is not run by any check in this repository. [triangle.cpp.txt](evidence/triangle.cpp.txt) records the source used. [repeated-run.txt](evidence/repeated-run.txt) contains the archived repeat through side 12. The different [row 11 program](evidence/row11.cpp.txt) visits legal sets in increasing occupied-row order, counting the current prefix once before extending it. Its [saved output](evidence/row11.txt) includes 3,634,976 and 264,544 for k = 9 and 10. Both programs came from the same AI-assisted project. Their agreement is not an independent human review.

**Algorithm audit.** At the current row the column mask and the two masks of diagonal exclusions encode exactly the attacks of earlier queens. A skip shifts the diagonal masks. Placing in an allowed column marks that column and shifts both diagonal masks including the new bit. Bits beyond the board can never move back in the same direction. Disjoint decisions partition the legal completions. Among the first four rows only the first queen, if present, is reflected. Every discarded noncentral branch has an equally large retained partner. A central queen has weight one. Once the first four rows have been skipped there is no symmetry quotient. For the last two rows the masks A,B give allowed columns against the prefix alone. Two occupied rows give
`|A||B| − |A∩B| − |(A<<1)∩B| − |(A>>1)∩B|`.
The three forbidden differences 0, 1, −1 are disjoint. The empty and one-queen cases are added separately. Unsigned 32-bit masks suffice through n = 15. The first-queen weight is at most 2, the pair term before weighting at most 225, and all positive counts together are bounded by the rook total at 15, namely 306,827,170,866,106, below 2^64. Each parallel task writes a separate result. This proof of the counting rule leaves execution and data integrity as separate questions.

**Additional checks.** Empty and singleton columns are elementary. For 2 to 8 queens the program multiplies the observed column by its generating-function denominator D and compares coefficients with the numerator P through degree 15. All row totals, the diagonal, the available half-density values and the 66-term prefix agree with OEIS. In every row a placement extends to at most (n−k)² choices. The dihedral check uses the absence of reflection stabilizers for k ≥ 2. A reflected pair would attack each other, and two fixed cells on a reflection axis also attack. Quarter-turn invariance requires k = 0 or 1 modulo 4. A half turn on an even board requires even k. These give the factors 2, 4 and 8 tested in the script.

**Adversarial test.** Shifting eight units from (n,k) = (15,10) to (15,9) passes all the aggregate and structural tests. Shifting the same amount to (15,8) fails the series check. A checksum protects the saved numbers against edits. It does not show that they are correct. Independent coefficients of the queen graph independence polynomial for n = 12 to 15 would be particularly valuable.

## Data credits

[checks/oeis.json](checks/oeis.json) contains selected numerical prefixes from the [OEIS Foundation data](https://github.com/oeis/oeisdata/tree/539e9c691cf8155b3c1aee211f57bd15f6acab75), reformatted with offsets, under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). See [A348129](https://oeis.org/A348129), [A287227](https://oeis.org/A287227), [A000170](https://oeis.org/A000170), [A348130](https://oeis.org/A348130), [A178721](https://oeis.org/A178721), [A252593](https://oeis.org/A252593). The earlier project computed the complete triangle separately.

[checks/gf.json](checks/gf.json) contains degree 0 through 15 of the coefficient arrays P,D, stopping earlier if the polynomial ends, and SHA-256 digests of the full input files. The source is Bill Parker (Mind37), [q-queens-coefficients, data/queens](https://github.com/Mind37/q-queens-coefficients/tree/7c585e29687776c4cd91ab73c224f81be3308dd4/data/queens), [paper v1.0.3](https://doi.org/10.5281/zenodo.25073358). Adapted under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The input series are accepted as given. Their derivations are outside this audit.
