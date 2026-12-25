# What went wrong along the way

日本語は[下](#日本語)にあります。

[`boards.txt`](boards.txt) holds 22 boards that looked like spirals to us and were not. Each of them passed one of our tests or had one of our best scores, and still ends on the highway. They may be useful for testing a search program: a good test should turn all of them down.

| What we took for a spiral | What happened |
|---|---|
| No highway after 120,000 steps | Boards with 22, 86, 95 and 98 squares passed. The highway began between step 120,360 and step 145,203. |
| A short test of the walls | A board with 96 squares passed. The highway began at step 21,642. |
| At least 50 long walls in a row | Of 15 boards with 12 squares that passed, 7 ended on the highway. In the one we list it began at step 34,866. |
| At least 12 known joints in a row | 16 other boards with 12 squares passed. The highway began between step 13,038 and step 45,442. Seven of them are in the list. |
| Walls for a very long time | A board with 11 squares builds walls, with some breaks, until step 27,749. The highway began at step 29,758. |
| The frame grows north, west, south, east by two squares each time, for at least 60 sides | Of 8,268 different boards, 6,304 reached the highway, the last one at step 250,480. The other 1,964 still grow regularly after a million steps. |

What helps: 3 million steps or more, every turn accounted for by walls and known joints, and in the end a proof.

Other things that did not work:

- **Asking for a whole spiral at once.** For almost two hours we tried to raise a score (how regular the walk looks), or asked that the pattern after one lap be exactly the old pattern moved outwards. Nothing came of it. Real corners repeat only after two laps, or need a few laps to settle. Then we looked for the parts one at a time (a wall, a corner, a joint), each in a small and complete search, and only asked that the ant keep going for 60 laps. 13 minutes later we had put together the board with 288 squares.
- **The order of the frame as the only score.** It leads to boards that hardly build walls. The last five boards of the list are such ones.
- **Looking for the next square only near the end.** As long as we tried only squares that the ant reaches in the last 2,000 steps before the walls stop, we found nothing below 12.
- **One square at a time.** Many squares do nothing alone and help only together with a second one.
- **Believing our own list of joints.** Up to version 1.2 we wrote that there are corners of 191 and 254 steps. They are two joints with a very short wall between them (see "Shared pieces" in the main README).
- **A wrong option.** In one of the last searches a window began 1,440 steps too late, so squares that the ant reaches early were never tried. We noticed it when we checked the results, and ran everything again. A cheap test against mistakes of this kind: run the program once with settings under which a known spiral has to turn up, and see whether it does.

## 日本語

[`boards.txt`](boards.txt) に、私たちが渦だと思いかけて、結局ハイウェイになった配置を22個集めました。どれも、そのとき使っていた検査のどれかに合格したか、点数がいちばん高かったものです。探すプログラムを試すときに使えます（よい検査なら、22個とも不合格にできるはずです）。

| 渦だと思った理由 | 実際には |
|---|---|
| 120,000歩までハイウェイにならない | 22個、86個、95個、98個の配置が合格した。120,360歩から145,203歩のあいだにハイウェイになった |
| 壁の短い検査 | 96個の配置が合格した。21,642歩からハイウェイ |
| 長い壁が50以上続く | 合格した12個の配置15個のうち、7個がハイウェイになった。載せたものは34,866歩から |
| 知っているつなぎが12以上続く | ほかの12個の配置が16個合格した。13,038歩から45,442歩のあいだにハイウェイになった（うち7個を載せた） |
| 壁がとても長く続く | 11個の配置が、ときどき崩れながらも27,749歩まで壁を作った。29,758歩からハイウェイ |
| 枠が北→西→南→東の順に2マスずつ、60辺以上広がる | ちがう配置8,268個のうち、6,304個がハイウェイになった（いちばん遅いもので250,480歩）。残りの1,964個は、100万歩のあとも規則的に広がっている |

役に立ったのは、300万歩以上動かすこと、曲がり方を全部「壁」と「知っているつなぎ」で説明できるか見ること、そして最後に証明することです。

ほかに、うまくいかなかったこと：

- **渦をまるごと探す**：はじめの2時間近くは、動きの規則正しさを点数にして上げていったり、「1周後の模様が、元の模様をずらしたものとぴったり同じ」という条件で探したりして、うまくいきませんでした。本物の角は、2周で1組だったり、落ち着くまでに数周かかったりするからです。そのあと、部品（壁、角、つなぎ）を1つずつ、小さな範囲で全部調べて、「60周続くかどうか」だけを見るようにしたら、13分で288個の配置ができました。
- **枠の順番だけを点数にする**：壁をほとんど作らない配置ばかりになります。一覧の最後の5個がその例です。
- **次のマスを終わり近くだけで探す**：壁が止まる前の2,000歩に踏むマスだけを試していたあいだは、12個より少ないものは見つかりませんでした。
- **1個ずつ足す**：1個だけでは何も起きず、もう1個とそろって初めて役立つマスがたくさんあります。
- **自分たちの部品の表を信じすぎた**：1.2版まで、191歩と254歩の角があると書いていました。実際は、とても短い壁をはさんだ2つのつなぎでした（はじめのページの「共通の部品」）。
- **設定のまちがい**：最後のほうの探索の1つで、範囲の始まりが1,440歩遅くなっていて、早く踏むマスを1つも試していませんでした。結果を見直したときに気づき、全部やり直しました。知っている渦が必ず出てくるはずの設定で一度動かして、本当に出てくるかを見ると、こういうまちがいに簡単に気づけます。
