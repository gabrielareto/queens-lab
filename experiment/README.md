# Reproducing the all-degree comparison

Use Linux, GNU C++17 and Python 3, with assertions enabled. Work from this directory. The scope of the note is `centro.cpp` in compact mode 0. The source is retained verbatim for reproducibility of the earlier layer measurements. Its other modes are exploratory controls outside the claimed implementation.

```sh
bash check.sh
g++ -std=c++17 -O3 -march=native centro.cpp -o centro
g++ -std=c++17 -O3 -march=native direct.cpp -o direct
./centro 8 0
./direct 8
python3 -B results.py
```

Both commands for side eight print `8 0 1 64 1288 10320 34568 46736 22708 3192 92`. The first two integers are the side and mode. An optional board file follows the positional arguments. Use exactly n rows, each with n characters, `.` for allowed and `#` for forbidden. All attacks pass through forbidden cells. Supply a decimal integer side from 1 through 13. Inputs are assumed well formed. Use the specified range only. Fixed-width fields, compiler behavior and resource availability are outside Lean.

## Checks

`check.sh` builds in a temporary directory with undefined-behavior checks. It runs the following controls.

- `tiny.cpp` tests cancellation, multiplicity, the two limits of the product claim at sides three and five, and reflection detection.
- `odd_oracle.cpp` checks inverse transitions and groups against independently generated expectations, observes the join and checks cancellation. It includes the source under test for instrumentation. Its 624 boards include sparse examples at sides 11 and 13.
- `compare.py` compares count vectors through side nine on the full board and with cell (0,0) forbidden. It also checks direct search with reflection disabled. `results.py` checks stored counts, matches new small vectors and recomputes median times and peak resident memory.
- `subsets.py` builds a four-coordinate oracle by summing legal subsets over every allowed-cell pattern for sides one through four. It uses direct enumeration of nonattacking cell sets on 72 further deterministic sparse boards through side 13. The latter also test `--two`, `--check-last`, `--full-layer` and both direct modes. A fixed seed controls the boards.

## Timings

For the longer comparison, replace 6 by one available logical CPU. Timings are end-to-end child process elapsed seconds, CPU seconds and peak resident memory in KiB from Linux `wait4`. The Python launcher can set a lower floor for reported resident memory on small runs. The CPU was an Intel Xeon Platinum 8573C, Linux, GCC 14.2.0. Other processes shared the host. No uncertainty intervals or projections are inferred.

```sh
taskset -c 6 python3 -B compare.py ./centro ./direct --long > my-direct.csv
python3 -B results.py my-direct.csv
taskset -c 6 python3 -B layers.py ./centro > my-layers11.csv
```

[direct.csv](direct.csv) contains all 84 completed records of the long comparison. Above side ten use three repetitions on full boards, reversing the two programs in the second repetition. Use one on each corner-deleted board. The bitboard control visits each nonempty placement when the final queen is appended, using a population count. It doubles reflected cases when the first occupied row breaks column-reflection symmetry and the board permits this, retaining central choices with weight one. Its `--plain` option disables this shortcut. These two modes share the same search. The signed program reuses a prefix on row-symmetric odd boards. Both programs return the same complete vector in every case. Median times on the full side-13 board were 7.6423 s for direct and 12.8326 s for signed. The corner-deleted measurements were single observations.

[impar11.csv](impar11.csv) and [impar13.csv](impar13.csv) are earlier runs of the same signed source. Compare `whole` (`--full-layer`) with `inverse` (default). The switch also affects construction of the preceding layer at sides 11 and 13. The other controls restore final tests (`guard`) or disable symmetry sharing (`two`). Compare within a series. The newer runner `layers.py` checks the earlier protocol against the direct vectors. `python3 -B layers.py ./centro --13` requires substantial memory. The control peaked above 3 GiB. Four side-13 control attempts ended with SIGKILL, two per board, with no count or timing retained. The cause was undetermined. Only completed runs are in the files. There are two full-board measurements per primary variant and one successful corner-deleted whole-layer control. No failures were assigned artificial times.

Counters `lookups` and `readouts` measure predecessor probes and entries scanned in the final query. `rawlast` counts emissions before cancellation. `last_nz` counts retained nonzero outputs across masks, `maxbatch` the largest retained group, and `hits` counts visited compatible pairs in the explicit crossing paths. They are separate from logical request bounds, elapsed time and resident memory. The number of groups and entries is data dependent.
