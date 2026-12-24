# Langton's ant: 97 black squares that never build a highway

[日本語](README.ja.md)

![The 97 squares, and the board after 200,000 steps](figure.png)

Langton's ant turns right on a white square and left on a black one, flips the square, and moves one step forward.
From an all-white grid it ends up building a "highway": the same 104 turns, repeated forever.
The *highway conjecture* said that this happens from every starting board with finitely many black squares.

Benjamin Gundersen disproved the conjecture in December 2026 with a board of **741** black squares [1].
This repository gives a board with **97** black squares that never builds a highway either, with a proof checked by Lean 4.

When we published this on December 23, 2026, 97 was the smallest proven example we knew of.
Within a day, boards with 18, 15 and 12 black squares appeared. **The smallest we know of now is 12, found by Peiyuan Cai** [4]; see [Since then](#since-then).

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

## Check it yourself

```
python3 check.py          # simulates the board with the bare rules, a few seconds
ulimit -s unlimited       # the proof needs a large stack
lean Langton97.lean       # checks the proof, about 5 minutes
```

The version of Lean is in `lean-toolchain` (4.33.0); no other library is needed.

`cells.txt` lists the 97 squares as `x y` (x to the east, y to the north). The ant starts at (0, 0) facing north; its own square is white.
The Lean file uses the same board shifted by (-18, -20), so there the ant starts at (-18, -20).

## Why it never ends

The ant walks around a square frame that it keeps rebuilding a little farther out.
After 25,739 steps the walk is completely regular. Two trips around the frame consist of 16 straight wall runs, made of a 32-step block, joined by fixed pieces (corners and joints).
In every next pair of trips, each run is exactly one block longer and the fixed pieces stay the same.
The proof shows that the turns at each square copy the turns at a partner square in the previous pair of trips, so if one pair of trips works, the next one works too. The first pair is checked by computation inside Lean.

## How it was found

- It began with a news story saying that a board without a highway had been found. As an experiment, I asked an AI system (Claude Opus 5.6) to find one without looking at the published answer. It found a board with 288 black squares.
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
| **12** | **Peiyuan Cai** [4] | December 24, 03:06 |

Several people took many more steps between 741 and 97. Bartosz Naskręcki keeps the full list, with credits, pictures and checks [5]. The times above come from it.

The 12-square board is a wonderful result, and we congratulate Peiyuan Cai on it. Its proof was adapted from the one in this repository, and so was the proof of a 19-square board by blueprint202609 [6]. If ours was of some small help there, we are very happy.

We are looking for 11 squares or fewer ourselves. It is hard, and we have not found any.
From 741 to 12 took about a week. We think this was possible because everyone shared their results. It is a joy to take part in this friendly race.

## Notes that may help

- **How low can it go?** Boards with one [7], two [8] or three [9] black squares are reported to always lead to the highway. To-marigi also reports that every board with at most six black squares, all inside the 11 × 11 box around the ant, reaches the highway [10]. We have not checked these results. If the first three are right, the smallest number is somewhere from 4 to 12.
- **Shared pieces.** Once regular, the boards with 97, 19, 18, 15 and 12 squares are all built from the same few parts: walls made of the 32-step block, and connecting pieces of only seven kinds. Counted in steps, the pieces are:
  - straight on: 14, 26, 56, 89
  - around a corner: 49, 152, 191

  The boards with 97 and 19 squares use all seven, Peiyuan Cai's 12 uses all but the 26, and the ones with 18 and 15 use only 14, 49, 56 and 152. The 42 boards listed below are built from the same pieces: 17 of them use all seven, the other 25 all but the 26. (A wall can be very short: one in the 19-square board, and one in each of those 17, is always 13 steps long.)
- **Small changes did not get us lower.** For each of the boards with 18, 15 and 12 squares we removed up to three squares and added fewer than we removed, in every possible way (about 335 million boards in all). We found no spiral (a frame that keeps growing forever, like the one here) among them. The added squares were those the ant first reaches within 3,500 steps. We gave up on a board when it built no wall for 1,400 steps, or when the ant was more than about 90 squares away and no clear spiral had formed, so we may have missed something.
- **We have not found 11 or fewer.** We ran about 1.7 billion boards with five squares, where the ant first reaches three of them within 250 steps, the fourth within 1,050 and the fifth within 1,100. In about 200,000 of them the first two straight walls were joined by a left corner of a kind we know. From each of these we made a small search that adds squares up to eleven, and from the more promising ones a much larger one. We found nothing. The same large search, started from the first four squares of Peiyuan Cai's board, finds 12-square boards within a minute. Unpromising boards were dropped on the way, so boards with 11 or fewer may still exist.
- **More boards with 12 squares.** In the order in which the ant first reaches them, the first six squares of Peiyuan Cai's board are `(2,0) (-2,1) (2,-3) (1,9) (9,-2) (9,4)`. With these six kept and a different choice of the other six, we found 42 more boards. We only ran them for 30 million steps. Bartosz Naskręcki has since proved all 42 and added them to his page [5]. Thank you! Four others looked like spirals for a while, but were on the highway after about 18,000 steps. We searched with the first four or six squares fixed, so boards that start differently may well exist.

  <details><summary>The 42 boards (the other six squares of each)</summary>

  ```
  (2,7) (11,-1) (4,10) (2,11) (1,11) (3,-10)
  (4,10) (2,-11) (3,-10) (16,-3) (2,16) (1,21)
  (4,10) (2,-11) (3,-10) (16,-3) (2,16) (6,22)
  (4,10) (2,-11) (3,-10) (16,-3) (2,16) (10,20)
  (4,10) (2,11) (1,11) (2,-11) (3,-10) (16,-3)
  (4,12) (1,13) (2,-11) (3,-10) (16,-3) (1,17)
  (4,12) (1,13) (2,-11) (3,-10) (16,-3) (6,18)
  (4,12) (1,13) (2,-11) (3,-10) (16,-3) (10,16)
  (4,12) (1,13) (4,-12) (5,-12) (16,-3) (1,17)
  (4,12) (1,13) (4,-12) (5,-12) (16,-3) (6,18)
  (4,12) (1,13) (4,-12) (5,-12) (16,-3) (10,16)
  (4,12) (2,-11) (3,-10) (16,-3) (1,17) (12,18)
  (4,12) (2,-11) (3,-10) (16,-3) (3,15) (1,17)
  (4,12) (2,-11) (3,-10) (16,-3) (3,15) (6,18)
  (4,12) (2,-11) (3,-10) (16,-3) (5,16) (4,16)
  (4,12) (2,-11) (3,-10) (16,-3) (10,16) (3,15)
  (4,12) (4,-12) (5,-12) (16,-3) (1,17) (12,18)
  (4,12) (4,-12) (5,-12) (16,-3) (3,15) (6,18)
  (4,12) (4,-12) (5,-12) (16,-3) (10,16) (3,15)
  (11,-1) (4,10) (2,-11) (3,-10) (2,16) (1,21)
  (11,-1) (4,10) (2,-11) (3,-10) (2,16) (6,22)
  (11,-1) (4,10) (2,-11) (3,-10) (2,16) (10,20)
  (11,-1) (4,10) (2,11) (1,11) (4,-12) (5,-12)
  (11,-1) (4,10) (4,-12) (5,-12) (2,16) (1,21)
  (11,-1) (4,10) (4,-12) (5,-12) (2,16) (6,22)
  (11,-1) (4,10) (4,-12) (5,-12) (2,16) (10,20)
  (11,-1) (4,11) (3,12) (1,11) (2,-11) (3,-10)
  (11,-1) (4,12) (1,13) (2,-11) (3,-10) (1,17)
  (11,-1) (4,12) (1,13) (2,-11) (3,-10) (6,18)
  (11,-1) (4,12) (1,13) (2,-11) (3,-10) (10,16)
  (11,-1) (4,12) (1,13) (4,-12) (5,-12) (1,17)
  (11,-1) (4,12) (1,13) (4,-12) (5,-12) (6,18)
  (11,-1) (4,12) (1,13) (4,-12) (5,-12) (10,16)
  (11,-1) (4,12) (2,-11) (3,-10) (1,17) (12,18)
  (11,-1) (4,12) (2,-11) (3,-10) (3,15) (1,17)
  (11,-1) (4,12) (2,-11) (3,-10) (3,15) (6,18)
  (11,-1) (4,12) (2,-11) (3,-10) (5,16) (4,16)
  (11,-1) (4,12) (2,-11) (3,-10) (10,16) (3,15)
  (11,-1) (4,12) (4,-12) (5,-12) (3,15) (1,17)
  (11,-1) (4,12) (4,-12) (5,-12) (3,15) (6,18)
  (11,-1) (4,12) (4,-12) (5,-12) (5,16) (4,16)
  (11,-1) (4,12) (4,-12) (5,-12) (10,16) (3,15)
  ```

  </details>
- **How the frame grows.** In the boards with 97, 19, 18, 15 and 12 squares, from some step on, the frame around all visited squares grows by two squares at a time, always in the order north, west, south, east (from about step 3,960 for our 97 and about step 970 for Peiyuan Cai's 12; checked up to 3 million steps). Scoring a board by how long this order lasts and by how regular its walls are made our search much faster. With the six squares above fixed, it finds boards with 12 squares in seconds. It has not given us 11 or fewer so far.
- **A near miss with 11.** This board, also found from Peiyuan Cai's, goes on building walls, with some breaks, until step 27,749, but the highway starts at step 29,758. (On an empty board it starts at step 9,977.) A long run of walls does not always mean a spiral.

  `(-2,1) (1,9) (2,-11) (2,-3) (2,0) (2,16) (3,-10) (4,10) (9,-2) (9,4) (11,-1)`

Coordinates are as in `cells.txt`: x to the east, y to the north, ant at (0, 0) facing north. These notes are results of computer searches and are separate from the proof of the 97-square board. If you find a mistake or something we missed, we would be glad to hear about it.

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
