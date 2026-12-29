# Finite checks for the top three coverage levels

On side n use coordinates from −floor((n−1)/2) through floor(n/2) on both axes. Queens occupy distinct cells and **can attack one another**. Count occupied or attacked cells once each. Keep distinct placements related by symmetry. For k queens, let B be a proposed maximum. Enumerate every placement reaching B−2, including any scoring above B that would falsify the proposal.

## Reproduction

From this directory use Python 3.10+ and GCC or Clang with C++17.

```sh
python3 compare_checks.py
```

Expected output is “78 boards, 14762 placements. Exact families, scores and CSV statistics agree.” This command compiles two programs in a temporary directory, checks the entire list of hits in memory and needs no network. On a compiler without the local CPU tuning flag, remove `-march=native` from the script. It affects speed only. To reproduce the recursive call counts as well, or view the actual coordinates, use

```sh
c++ -O3 -march=native -std=c++17 second_check.cpp -o check
./check > fresh.csv
diff -u second_check.csv fresh.csv
./check --sets > sets.txt
```

Each line in the last file gives k, n, deficit, a 0/1 indicator of any attack, and the sorted coordinate pairs. The proposed B values for five queens are n² on 9–11, 134 on 12 and 20n−108+e thereafter, with e = n mod 2. For six queens the values on 13–21 are 165, 186, 209, 231, 255, 277, 301, 323, 347. From 22 use 24n−158. Every search reaches B with at least one independent placement and no hit exceeds B.

In `second_check.csv`, countj is the number at deficit j. attacksj is its subset containing an attacking pair. samej compares complete centred sets at n and n+2 for n ≤ 47. common counts placements optimal at **every side from n through 49**, with both endpoints included. It gives the permanent intersection for n ≤ 48 after the induction below. radius is the greatest absolute coordinate in all three levels combined. calls counts fixed-order search calls including each root.

## Why both searches are exhaustive

**Fixed order.** In `second_check.cpp`, each square has a mask built by eight rays. Its gain is the number of as yet uncovered cells in the mask. For r remaining queens and D more cells needed, the gains of any successful completion must sum to at least D. Some member must have gain g with rg ≥ D. Use a fixed order on squares, obtained by scanning rows and columns from the centre out. In a particular successful completion choose its earliest member i meeting this test. Branch on every qualifying i, removing i and only those earlier cells that also qualify. Earlier low gains remain available. If another member j is used, then
g(i) + g(j) + (r−2) max g ≥ D,
where all gains refer to the current node. Remove cells failing this necessary test too. Take the union with i's mask and recurse. Every successful completion survives in a unique branch at each step. The last step records every qualifying cell. No symmetry reduction is used.

**Ranked order.** The alternative in `symmetric_check.cpp` adapts the earlier six-queen search to either count. It builds masks by coordinate comparisons. Move a member of maximum single coverage to the fundamental triangle by symmetry. Allow every other cell of no greater coverage, unless its score plus k−1 copies of the root score is too small. At later nodes rank by current gain, breaking ties by index. The first member in the ranking of any successful extension starts a suffix whose r largest gains must sum to at least D. Another member of gain h must satisfy (r−1)g+h ≥ D, where g is the first member's gain. Both bounds are monotone in the corresponding loops. Retain the appropriate suffix and recompute ranks on descent. Expand hits under all eight symmetries with duplicate removal.

The comparator checks equality of the resulting sets on each board. It counts uncovered cells by excluding occupied rows and columns and testing both diagonal labels, checks attacks, and recomputes all family statistics. The implementations differ in order, coverage construction and symmetry handling but share the union bound. Both were produced by ChatGPT for this project, with no claim of independent human review.

## Extending the checks

Use the previous four-queen bound U₄(n) = 16n−72 and proceed in order, five then six. For n ≥ 50 an attacking pair allows one member to be removed at cost at most 3(n−1). The gaps below B are at least n−33+e for five and n−47−e for six, both above two. For an independent placement with an edge queen the cost of removal is at most 3n−3k+1, giving gaps n−22+e and n−33−e respectively. To see the cost, take the queen as origin on the top edge. A remaining queen (x,v) with x positive and v signed shares at least (x,0), (0,v), (|v|,v) with that queen. These cells are distinct across the other queens by independence.

Thus a placement reaching B−2 is interior. Deleting its frame loses at most 8k and leaves a placement reaching B(n−2)−2. Every placement in these three classes on sides 48 and 49 is independent with all coordinates of magnitude at most five. Line intersections then have coordinates of magnitude at most 15. For such placements adding any further frame gives exactly 8k distinct new cells. Consequently each exact deficit class persists in both directions. The unrestricted maxima and all the reported sets follow by induction on each parity.

## What changes last

| Queens | Last attacking placement within t for t = 0,1,2 | Last mismatch of any level through t with side n+2 | First side with a permanent optimum |
|---|---|---|---|
| 5 | 9, 9, 12 | 17, 17, 17 | 12 |
| 6 | 13, 13, 14 | 21, 23, 23 | 22 |

The five points (−2,−2), (−1,0), (0,2), (1,−1), (2,1) win from side 12. Adding (4,−3) gives a six-queen winner from side 22. For five queens there are two permanent winners from 12 and ten from 13. For six there are sixteen from 22. The first gap at deficit one persists from 15 for five queens and 24 for six. On all these sides deficit two is attained.
