# Langton's ant: 97 black squares that never build a highway

[日本語](README.ja.md)

![The 97 squares, and the board after 200,000 steps](figure.png)

Langton's ant turns right on a white square and left on a black one, flips the square, and moves one step forward.
From an all-white grid it ends up building a "highway": the same 104 turns, repeated forever.
The *highway conjecture* said that this happens from every starting board with finitely many black squares.

Benjamin Gundersen disproved the conjecture in December 2026 with a board of **741** black squares [1].
This repository gives a board with **97** black squares that never builds a highway either, with a proof checked by Lean 4.

When we published this on December 23, 2026, 97 was the smallest proven example we knew of.
Within a day, boards with 18, 15 and 12 black squares appeared; the 12 was found by Peiyuan Cai [4].
On December 25 our own search found **two boards with 10 black squares**, both proved in Lean 4. As far as we know, 10 is the smallest number so far; see [Ten black squares](#ten-black-squares) and [Since then](#since-then).

## What is proved

`Langton97.lean` (Lean 4, core library only) proves:

```lean
theorem never_periodic (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn (t + P) = turn t
theorem no_highway : ¬ ∃ N, ∀ t, N ≤ t → turn (t + 104) = turn t
theorem cells_count : cells.length = 97 ∧ cells.Nodup
```

`turn t` is the turn (left or right) the ant makes at step `t`. On a highway the turns repeat with period 104 from some step on.
`no_highway` says that this never happens, however long one waits, so the ant never settles into a highway.
`never_periodic` says the same for every period.

To trust the statement one has to read only the definitions `State`, `step`, `run`, `cells`, `start` and `turn` at the top of the file.
There is no `sorry`, no `native_decide` and no extra axiom: Lean reports `propext`, `Classical.choice` and `Quot.sound` only.

The files in [`ten`](ten) prove the same for the two boards with 10 squares and for 15 boards with 11, and the ten files in [`twelve`](twelve) for ten boards with 12; see [Ten black squares](#ten-black-squares) and [Notes that may help](#notes-that-may-help).

## Check it yourself

```
python3 check.py          # simulates the board with the bare rules, a few seconds
ulimit -s unlimited       # the proof needs a large stack
lean Langton97.lean       # checks the proof, about 5 minutes
lean ten/Langton10_1.lean      # the first board with 10 squares, about 2.5 minutes
lean ten/Langton11_1.lean      # one of the 15 proofs for 11 squares, 1 to 3 minutes
lean twelve/Langton12_1.lean   # one of the ten proofs for 12 squares, about 2 minutes
python3 ten/check.py ten/boards.txt   # simulates the boards with 10 and 11 squares with the bare rules
```

The version of Lean is in `lean-toolchain` (4.33.0); no other library is needed.

There are three more folders:

- [`generator`](generator): a program that writes the proof file for a given board. All the proof files here can be made with it, and it works for other boards too.
- [`exhaust`](exhaust): the program and the settings behind the numbers below where we say that we tried every combination (one of them has not been repeated yet; this is said there).
- [`failures`](failures): a list of boards that looked like spirals to us and were not, and other things that went wrong.

`cells.txt` lists the 97 squares as `x y` (x to the east, y to the north). The ant starts at (0, 0) facing north; its own square is white.
The Lean file uses the same board shifted by (-18, -20), so there the ant starts at (-18, -20).

## Ten black squares

![The first board with 10 squares, and the spiral it makes](ten/board1.png)

| Proof | Squares |
|---|---|
| [`Langton10_1.lean`](ten/Langton10_1.lean) | `(2,0) (3,3) (-2,1) (7,1) (1,7) (0,6) (6,5) (3,9) (9,-2) (11,-3)` |
| [`Langton10_2.lean`](ten/Langton10_2.lean) | `(2,0) (3,3) (-2,1) (7,1) (1,7) (0,6) (6,5) (3,9) (11,-3) (11,-2)` |

The two boards differ in a single square: `(9,-2)` in the first, `(11,-2)` in the second. The walk is completely regular from step 3,188 on in the first board and from step 3,172 on in the second. It uses the same walls and connecting pieces as the boards with 12 squares.

We then kept the first eight squares of the table and added one, two or three others:

- One or two: we tried every combination of squares that the ant reaches in its first 20,000 steps (4,289 and 7,954,719 boards). One was never enough, and two gave exactly the two boards above.
- Three: we tried only the squares the ant reaches before its walls stop, or up to 200 steps after that (55 million boards). This was done with a faster program that gives up on boards which look hopeless, and it has not been repeated yet with the program in [`exhaust`](exhaust). Apart from boards that already contain one of the two above, this gave **11 boards with 11 squares**.

### Eleven black squares

So far we have found 15 boards with 11 squares, and all of them are proved in Lean 4. The first eleven consist of the eight squares from the table above and these three:

| Proof | The three added squares |
|---|---|
| [`Langton11_1.lean`](ten/Langton11_1.lean) | `(17,-2) (17,4) (22,-5)` |
| [`Langton11_2.lean`](ten/Langton11_2.lean) | `(16,-1) (17,4) (22,-5)` |
| [`Langton11_3.lean`](ten/Langton11_3.lean) | `(17,-6) (17,-2) (23,-2)` |
| [`Langton11_4.lean`](ten/Langton11_4.lean) | `(12,-4) (12,-3) (13,-4)` |
| [`Langton11_5.lean`](ten/Langton11_5.lean) | `(12,-1) (14,-5) (15,-3)` |
| [`Langton11_6.lean`](ten/Langton11_6.lean) | `(12,-1) (15,-3) (15,-2)` |
| [`Langton11_7.lean`](ten/Langton11_7.lean) | `(13,-2) (15,-3) (15,-2)` |
| [`Langton11_8.lean`](ten/Langton11_8.lean) | `(14,-4) (15,-3) (15,-2)` |
| [`Langton11_9.lean`](ten/Langton11_9.lean) | `(14,-4) (14,0) (21,0)` |
| [`Langton11_10.lean`](ten/Langton11_10.lean) | `(16,-1) (17,4) (20,-9)` |
| [`Langton11_11.lean`](ten/Langton11_11.lean) | `(17,-2) (17,4) (20,-9)` |

The other four begin differently:

| Proof | Squares |
|---|---|
| [`Langton11_12.lean`](ten/Langton11_12.lean) | `(-3,-2) (-4,-2) (-5,-1) (-3,1) (-8,-6) (-10,-7) (0,6) (4,1) (-13,-6) (-9,-11) (-10,-18)` |
| [`Langton11_13.lean`](ten/Langton11_13.lean) | `(-3,-2) (-4,-2) (-5,-1) (-3,1) (-8,-6) (0,6) (-6,-7) (4,1) (-13,-6) (-9,-11) (-10,-18)` |
| [`Langton11_14.lean`](ten/Langton11_14.lean) | `(0,-3) (0,-8) (1,-8) (5,-8) (6,-4) (13,-13) (-1,-13) (3,-14) (16,-9) (17,-4) (18,0)` |
| [`Langton11_15.lean`](ten/Langton11_15.lean) | `(-3,-2) (-4,-2) (-5,-1) (-3,1) (-8,-6) (-6,-9) (0,6) (-8,-11) (4,1) (-13,-6) (-4,-15)` |

![Three boards with 11 squares that begin differently, and their spirals after 60,000 steps](ten/board11.png)

Once a spiral is regular, its walls and connecting pieces come back in a fixed order (the pieces are listed under [Notes that may help](#notes-that-may-help)). The two boards with 10 squares and the first eleven boards here all have the same order. `Langton11_12` and `Langton11_13` have the same order as the board with 15 squares by "Not a chance" and a friend. The orders of `Langton11_14` and `Langton11_15` differ from those of all the other boards we compared.

In all these boards, removing any single square brings the highway back (checked by simulation).

We do not know whether 9 squares or fewer are possible. We are looking, and have not found any.

## Why it never ends

The ant walks around a square frame that it keeps rebuilding a little farther out.
After 25,739 steps the walk is completely regular. Two trips around the frame consist of 16 straight wall runs, made of a 32-step block, joined by fixed pieces (corners and joints).
In every next pair of trips, each run is exactly one block longer and the fixed pieces stay the same.
The proof shows that the turns at each square copy the turns at a partner square in the previous pair of trips, so if one pair of trips works, the next one works too. The first pair is checked by computation inside Lean.

## How it was found

- It began with a news story saying that a board without a highway had been found. I watched [a video about it by Yパパ](https://www.youtube.com/watch?v=OemtG4KH8AI) (in Japanese) and wanted to check for myself. As an experiment, I asked an AI system (Claude Opus 5.6) to find one without looking at the published answer. It found a board with 288 black squares.
- We then looked at the published 741-square board [1] and compared the two. They share the same 32-step wall block, which suggested that our board might be right.
- To be sure, we proved it in Lean 4. **The idea of the proof follows [1]**: turns copied from a partner square, and induction over the trips.
- After that we reduced 288 to 97 by simulated annealing: remove, add or move squares, run the ant backwards or forwards, and keep the boards that still enter the regular regime.
- Removing any single one of the 97 squares gives a board that does build a highway (checked by simulation), so a smaller example needs a different arrangement.
- The AI (Claude Opus 5.6) played the main role in the search, the proof, the programs and this text. The proof does not depend on trusting it: Lean checks it.

## Since then

| Black squares | Who | First published (2026, UTC) |
|---:|---|---|
| 741 | Benjamin Gundersen [1] | December 16, 23:47 |
| 97 | this repository | December 23, 11:48 |
| 18 | Bartosz Naskręcki [2] | December 23, 19:38 |
| 15 | "Not a chance" and a friend [3] | December 23, 20:13 |
| 12 | Peiyuan Cai [4] | December 24, 03:06 |
| **10** | this repository | December 25 |

Several people took many more steps between 741 and 97. Bartosz Naskręcki keeps the full list, with credits, pictures and checks [5]. The times above come from it.

The 12-square board is a wonderful result, and we congratulate Peiyuan Cai on it. Its proof was adapted from the one in this repository, and so was the proof of a 19-square board by blueprint202609 [6]. If ours was of some small help there, we are very happy.

Our own search for fewer squares learned a great deal from what others had shared, above all from Peiyuan Cai's board. It led us to the boards with 11 and 10 squares.
From 741 to 10 took a little over eight days. We think this was possible because everyone shared their results. It is a joy to take part in this friendly race.

## Notes that may help

- **How low can it go?** Boards with one [7], two [8] or three [9] black squares are reported to always lead to the highway. To-marigi also reports that every board with at most six black squares inside the 13 × 13 box around the ant, or at most seven inside the 9 × 9 box, reaches the highway [10]. We have not checked these results. If the first three are right, the smallest number is somewhere from 4 to 10.
- **Shared pieces.** Once regular, the boards with 97, 19, 18, 15, 12, 11 and 10 squares are all built from the same few parts: walls made of the 32-step block, and connecting pieces of only six kinds. Counted in steps, the pieces are:
  - straight on: 14, 26, 56, 89
  - around a corner: 49, 152

  The boards with 18 and 15 squares, and `Langton11_12`, `Langton11_13` and `Langton11_15` among those with 11, use only 14, 49, 56 and 152. All the others use all six. The wall between two pieces can be very short: 13, 20 or 30 steps.

  (Up to version 1.2 we also counted corners of 191 and 254 steps as pieces of their own. On a closer look, 191 is 26 and 152 with a short wall of 13 steps between them, and 254 is 89 and 152 with the same short wall.)
- **Small changes did not get us lower.** For each of the boards with 18, 15 and 12 squares we removed up to three squares and added fewer than we removed, in every possible way (336,021,982 boards in all). Every one of them ended on the highway. The added squares were those the ant first reaches within 3,500 steps.
- **How 10 was found.** For a long time we found nothing below 12. Two changes helped. First, our search had been looking for the next square only among those the ant reaches in the last 2,000 steps before the walls stop; now it looks much further back. Second, for the more promising boards it adds two squares at once, in every possible way. A square often helps only together with another one: in the first board above, neither `(9,-2)` nor `(11,-3)` alone gives anything special.
- **What we tried for 9.** From the two boards with 10 squares we removed two squares and added one, and removed three and added one or two, in every possible way (135,423,834 boards). Every one of them ended on the highway. The added squares were those the ant first reaches between 1,500 steps before and 6,000 steps after the moment it would have met the first of the removed ones.

  We have searched more widely as well: promising sets of six or seven squares with every choice of the remaining three or two, and the boards with 10 squares with four removed and three added, more than ten billion boards in all. (This was done with a faster program that gives up on boards which look hopeless.) So far we have found no spiral with 9 squares. We may have missed something.
- **More boards with 12 squares.** In the order in which the ant first reaches them, the first six squares of Peiyuan Cai's board are `(2,0) (-2,1) (2,-3) (1,9) (9,-2) (9,4)`. With these six kept and a different choice of the other six, we first found 42 more boards. Bartosz Naskręcki has since proved all 42 and added them to the list in [5]. Thank you! When we later let our search run to its end, **10 more** turned up. We have proved these ten in Lean 4, in the same way as the 97; the files are in [`twelve`](twelve).

  With Peiyuan Cai's own board, that makes 53 boards that begin with these six squares, as far as we know. All but one of them fit a small table. Keep the six squares above and take one choice from each row:

  | Where | Choices |
  |---|---|
  | East | `(11,-1)` or `(16,-3)` |
  | South | `(2,-11) (3,-10)` or `(4,-12) (5,-12)` |
  | North | one of the 13 lines below |

  ```
  (4,10) (2,11) (1,11)
  (4,10) (2,16) (1,21)
  (4,10) (2,16) (6,22)
  (4,10) (2,16) (10,20)
  (4,11) (3,12) (1,11)
  (4,12) (1,13) (1,17)
  (4,12) (1,13) (6,18)
  (4,12) (1,13) (10,16)
  (4,12) (1,17) (12,18)
  (4,12) (3,15) (1,17)
  (4,12) (3,15) (6,18)
  (4,12) (10,16) (3,15)
  (4,12) (5,16) (4,16)
  ```

  All 2 × 2 × 13 = 52 combinations avoid the highway. The first choice every time gives Peiyuan Cai's board, and the ten new boards fill exactly the gaps that the first 43 had left. The one board outside the table is Peiyuan Cai's with `(2,7)` instead of `(2,-11)`. In each of the 53 boards, removing any single square brings the highway back (checked by simulation).

  **We do not know whether this is the whole list.** Our search took a board that works, removed two squares, added two others (within certain limits), and went on with every new board until nothing new turned up. As a further check we kept nine squares of Peiyuan Cai's board and tried every combination for the last three: once for the three in the north (210,340,596 boards), once for the three in the east and south (30,498,344 boards). Nothing beyond the 53 turned up. (The new squares were those the ant first reaches after the first six and within 5,000 steps, or 10,300 for the last one in the north.) There are also boards with 12 squares that begin differently. While searching we came across 21 that consist of the first eight squares of our boards with 10 and four others, and in which no square can be removed ([`ten/boards12.txt`](ten/boards12.txt), checked for 30 million steps). We did not look for these systematically, so there should be more. Several others looked like spirals for a while, but ended on the highway. In the latest case, `(4,10) (2,-11) (3,-10) (16,-3) (2,16) (4,22)` after the first six squares, the highway starts only at step 45,442.

  <details><summary>The ten new boards (the other six squares of each) and their proofs</summary>

  | Proof | Squares |
  |---|---|
  | [`Langton12_1.lean`](twelve/Langton12_1.lean) | `(11,-1) (4,12) (4,-12) (5,-12) (1,17) (12,18)` |
  | [`Langton12_2.lean`](twelve/Langton12_2.lean) | `(11,-1) (4,11) (3,12) (1,11) (4,-12) (5,-12)` |
  | [`Langton12_3.lean`](twelve/Langton12_3.lean) | `(4,10) (2,11) (1,11) (4,-12) (5,-12) (16,-3)` |
  | [`Langton12_4.lean`](twelve/Langton12_4.lean) | `(4,11) (3,12) (1,11) (2,-11) (3,-10) (16,-3)` |
  | [`Langton12_5.lean`](twelve/Langton12_5.lean) | `(4,12) (4,-12) (5,-12) (16,-3) (3,15) (1,17)` |
  | [`Langton12_6.lean`](twelve/Langton12_6.lean) | `(4,12) (4,-12) (5,-12) (16,-3) (5,16) (4,16)` |
  | [`Langton12_7.lean`](twelve/Langton12_7.lean) | `(4,10) (4,-12) (5,-12) (16,-3) (2,16) (10,20)` |
  | [`Langton12_8.lean`](twelve/Langton12_8.lean) | `(4,10) (4,-12) (5,-12) (16,-3) (2,16) (1,21)` |
  | [`Langton12_9.lean`](twelve/Langton12_9.lean) | `(4,10) (4,-12) (5,-12) (16,-3) (2,16) (6,22)` |
  | [`Langton12_10.lean`](twelve/Langton12_10.lean) | `(4,11) (3,12) (1,11) (4,-12) (5,-12) (16,-3)` |

  </details>
- **How the frame grows.** In the boards with 97, 19, 18, 15, 12, 11 and 10 squares, from some step on, the frame around all visited squares grows by two squares at a time, always in the order north, west, south, east (from about step 3,960 for our 97 and about step 970 for Peiyuan Cai's 12; checked up to 3 million steps). Scoring a board by how long this order lasts and by how regular its walls are made our search much faster. With the six squares above fixed, it finds boards with 12 squares in seconds.
- **A long run of walls that ends.** This board with 11 squares, found from Peiyuan Cai's, goes on building walls, with some breaks, until step 27,749, but the highway starts at step 29,758. (On an empty board it starts at step 9,977.) A long run of walls does not always mean a spiral. We have collected 22 boards like this in [`failures`](failures).

  `(-2,1) (1,9) (2,-11) (2,-3) (2,0) (2,16) (3,-10) (4,10) (9,-2) (9,4) (11,-1)`

Coordinates are as in `cells.txt`: x to the east, y to the north, ant at (0, 0) facing north. Apart from the proofs in `ten` and `twelve`, these notes are results of computer searches and are separate from the proof of the 97-square board. If you find a mistake or something we missed, we would be glad to hear about it.

## References

1. B. Gundersen, *Langton's ant need not build a highway*, v1.0.1, 2026. https://github.com/404RubberDuck/langton-ant/releases/tag/v1.0.1
2. B. Naskręcki, *An 18-square non-highway seed for Langton's ant*, 2026. https://hexagonmath.org/abs/2612.06705v1
3. "Not a chance" (@aa12312412516), post on X, 2026. https://x.com/aa12312412516/status/2135832678465520070
4. P. Cai, *Twelve black squares suffice for Langton's ant to avoid the highway*, 2026. https://hexagonmath.org/abs/2612.06991v1 (code and proof: https://github.com/Peiyuan-Cai/langton-ant-spiral-12)
5. B. Naskręcki, *Langton's ant without a highway*, 2026. https://nasqret.github.io/langton/ (source: https://github.com/nasqret/langton)
6. blueprint202609, *Langton's ant: a 19-cell counterexample to the highway conjecture*, 2026. https://github.com/blueprint202609/langton-ant-19
7. H. Ke, *Every one-black-cell Langton ant reaches the period-104 highway: a Lean-checked proof*, 2026. https://github.com/kehao95/langtons-ant-core/tree/main/one_black
8. imfinn, *Two black cells reach the exact standard highway*, 2026. https://github.com/imfinn/langton-two-black/tree/main/exact_two_black
9. Qunxing, *Langton's ant with three arbitrarily placed black cells*, 2026. https://github.com/Mutsu-Saki-841/Langton-Highway/tree/main/volume-ii/paper
10. To-marigi, *Langton's ant: exhaustive census to six black cells*, 2026. https://github.com/To-marigi/langtons-ant-highway

## License

MIT, see `LICENSE`.
