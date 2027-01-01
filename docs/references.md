# 文献

## 読めていない文献

次の文献は、本文を読めていない。
「見つからない」は、これらを除いた、読んだ範囲での話である。
理由の多くは、作業に使う環境のネットワークの設定が、論文のあるサイトを許可していないことである。

| 文献 | 分かっていること | 関わる問い |
|---|---|---|
| Petersen ほか (2003) | DeYoung & Pfenning (2022) 5 節の説明だけを読んだ。順序付きの型で、確保とデータの並びを表す。確保しないことについての定理があるかどうかは分からない。 | 問い 1、問い 4 |
| Wagner, Eisbach, Ahmed (2024) | 本文は取れる。読んだのは、公開の講演要旨と、本文の、語で探して当たった所だけである。C に似た言語の上で、参照カウントの持ち分を分離論理で表す。探した範囲では、実行のコストを数える所は、見つからなかった。 | 問い 4 |
| Wagner, Gierczak, Marshall, Li, Ahmed (2025) | 本文は取れる。読んだのは、要旨と、3 節の終わりの定理 3.2 と系 3.3 だけである。定理 3.2 は、空のヒープから始めて、空のヒープで終わる実行があることを言う。ほかの定義と定理は、[第三者による Lean の形式化](https://github.com/empath-nirvana/bolo-formalization)で写しを読んだだけで、本文とは照合していない。Matsushita & Ishii (2026) の 7 節は、借用を扱う既知の分離論理はどれもメモリリークがないことを保証しない、と書く。この文は、本文の定理 3.2 と、Lean で証明された定理と食い違う。ここでは、定理のほうに従う。 | 問い 2 |
| Wilshaw & Hutton (2027) | 第三者による Lean の形式化と、著者の配布コードの写しを一部読んだ。 | 問い 2 |
| Hofmann (2000, 2002) | 2000 年の論文は要旨だけを、2002 年の論文は Glover & Hoffmann (2026) による説明だけを読んだ。2000 年の論文は、再帰のある言語で書ける関数を特徴づけている。その言語のプログラムは `malloc` を呼ばない C に翻訳できるので、確保の回数は 0 である。入力ごとの領域の数と、解放の回数まで述べているかは分からない。 | 問い 1 |
| Ahmed ほか (2007) | 要約だけを見た。場所の中身の型を変える書き換えのある、線形な言語である。型の付いた項が止まることや、確保の回数まで、定理が言うかどうかは分からない。ある場所の型が、別の場所の中身に依存する場合を扱うかどうかも、分からない。2026-12-29 に、作業に使う環境からつながるサイトの中で写しを探したが、見つからなかった。 | 問い 1、問い 2、問い 3 |
| Peters ほか (2026) | 要旨だけを読んだ。OxCaml で、値の型によってモードを自動で強めてよい条件を扱う。 | 問い 2 |
| Lorenzen, Gupta, Lindley (2026) | 草稿を開けていない。題名から、モードを一つの代数で説明する論文とみられる。借用を扱うかどうかは分からない。 | 問い 2 |
| Haslbeck & Lammich (2021) | 要旨だけを読んだ。LLVM の意味論にコストのモデルを足し、整列のプログラムの正しさと、最悪の計算量の上界を証明する。ヒープの断片とコストを一つの分離代数で扱うかどうかは、本文で確かめていない。 | 問い 4 |
| Loader (1994) | 要旨と、後の論文による説明だけを読んだ。 | 問い 2 |
| Rabern ほか (2013) | Gadouleau (2023) による説明だけを読んだ。 | 問い 2 |
| Grossman (2002)、Condit ほか (2007) | 要旨だけを読んだ。別名のある場所や、型が依存する場所を書き換えるときの制限を扱う。添字を貸す条件と同じことを述べているかもしれない。タグを書き換える代入に、残った中身が新しいタグの型の値でもあることを求める規則があるかどうかも、分からない。Condit ほか (2007) の検査器 Deputy の手引きと、それを使う SafeDrive の論文 (2006) も、本文を開けていない。検索の結果の要約では、Deputy は、タグを変えるときに、新しく選ばれた欄のポインタが null であることを確かめる。2026-12-29 に、作業に使う環境からつながるサイトの中で写しを探したが、見つからなかった。 | 問い 3 |
| Astrauskas ほか (2019) | 本文は取れる。読んだのは、要旨と、1 節から 4 節と 7 節の一部と、6 節だけである。ほかに、Grannan ほか (2025) の 5 節の説明と、Prusti の利用者向けの説明のページを読んだ。借り直しを、分離含意を証明することで扱う。扱う関数の範囲について、3 節は "Functions can use generics with trait bounds and lifetime parameters without constraints." と書く。前後の関係のあるライフタイムは、この範囲の外と読める。ライフタイムが二つ以上あるときに、分離含意がどういう形になるかは、確かめていない。Grannan ほか (2025) の 5 節は、当時の Prusti について、こう書く。"At time of writing, Prusti did not support re-borrowing in loops, re-borrows concerning nested lifetimes in types, or function calls using multiple lifetimes." | 問い 2 |
| Jung ほか (2018a) の本文と付録、Jung (2020) | 本文も付録も博士論文も取れる。読んだのは、本文の 1 節と 2.2 節と 7 節、3 節の一部、4.1 節と 8 節の冒頭、付録の、和への代入の規則、博士論文の 9 章の、型の説明と、和への代入の規則、11.1 節と 11.5.2 節の一部、11.2 節、11.5.3 節と 11.6 節と 11.7.4 節のはじめだけである。ライフタイム論理については、ほかに、Coq の証明コードの、第三者による写しで、補題の文だけを読んだ。包含の関係のあるライフタイムを終える順については、博士論文の 11.7.4 節が、モデルの内部の補題について、"In other words, to end a lifetime, shorter lifetimes must be already dead and longer lifetimes must be still alive." と書く。利用者に見える規則として、同じことを言うかどうかは、確かめていない。入れ子の形 (短いライフタイムが終わると、長い借用が戻る) を、別々の二つに分ける文があるかどうかは、分からない。 | 問い 2 |
| Xiao (2024) の本文の残り | 本文は取れる。読んだのは、1 章、3 章、4.1 節の一部、4.1.2 節、4.2 節の一部、5.3 節の定理の文、6 章、付録 A だけである。2 章、4 章の残り、5.1 節、5.2 節、5.4 節は、読んでいない。読んだ所は、[下の表](#読んで分かったこと)に書いた。どちらの順でも順に使える二つの分離含意が、精密さと余地のもとで別々に分かれる、という文 (`both-apart`) と重なるかどうかは、確かめていない。 | 問い 2 |
| Ho, Boisseau, Fromherz (2026) の本文の残り | 本文は取れる (arXiv:2612.35978)。読んだのは、要旨、1 節の一部、2 節の一段落、3.1.4 節の前半、3.3 節の前半と終わり、3.4 節の一部、3.8 節、5 節の一部だけである。借り直しを、貸した側の型に記録する型付けである。"Importantly, borrowing under an existing borrow (i.e., reborrowing) does not immediately create constraints between the different lifetimes" (2 節)。"Our system allows ending the lifetimes of an ADT independently of each other." (3.4 節)。借り直した参照が残らないことと、後方関数が分かれることを結ぶ定理は、読んだ範囲には、見つからなかった。値の中の参照に付ける印 ([`Reborrowed`](../SankhataTheory/Reborrowed.agda)) を型に持たせた型付けが、この型付けと同じものになるかどうかは、分からない。 | 問い 2 |
| Gorse の修士論文、Fischer ほか (2015)、Ho (2024) の博士論文の残り | 本文を開けていない。Gorse の修士論文は、Xiao (2024) の付録 A が、Prusti での借用の扱いの詳しい説明として引く。題は、Xiao (2024) の文献表による。年は、そこに書いていない。Fischer ほか (2015) は、Nakano (2019) が、レンズの法則のあいだの含意の出どころとして引く。題と年は、Nakano (2019) の文献表による。Ho (2024) は、10.1.3 節だけを読んだ。この周の文献役は、本文を取れなかった。 | 問い 2 |
| Hance の博士論文 | 開いていない。検索の結果に出ただけで、題と年も確かめていない。Hance ほか (2023) の point proposition の条件を、借用のライフタイムごとに要るかどうかで論じる節があるかどうかは、分からない。 | 問い 2 |
| Gäher ほか (2024) の本文の残り | 本文も付録も取れる。読んだのは、本文の 1 節、3.1 節、3.2 節、4.2 節、5 節、6 節と 7 節の一部と、付録の全体である。二つのライフタイムを持つ関数の仕様で、結果の参照が返す値を、引数の参照へ戻す部分を、ライフタイムごとに別々の資源として与えるかどうかは、確かめていない。 | 問い 2 |
| Astrauskas ほか (2022) の本文の残り、Ogawa ほか (2025)、Denis ほか (2022) | Astrauskas ほか (2022) は、著者の所属のサイトから取れる。読んだのは、3.1 節の後半、3.2 節のはじめ、4.4 節の一段落、6 節の一段落だけである。4.4 節は、分離含意を使う順を、借り直しのグラフから決める、と書く ("When a set of references expire, a topological sort of the DAG determines the order in which the magic wands associated to the edges should be applied.")。ほかの二つは、本文を開けていない。置いてあるサイトに、作業に使う環境からつながらないか、arXiv の版が見つからなかった。どれも、Rust の検証器の論文である。二つのライフタイムを持つ関数の仕様で、結果の参照が返す値を、引数の参照へ戻す部分を、ライフタイムごとに別々の資源として与えるかどうかは、確かめていない。 | 問い 2 |
| O'Hearn ほか (2004)、Gotsman ほか (2011) | 本文を開けていない。精密な述語と、連言の規則を扱う。二つの分離含意を別々に分ける文があるかどうかは、分からない。 | 問い 2 |
| Reynolds の講義ノート | 本文を開けていない。strictly exact と domain-exact という呼び名の出どころの一つだと、ほかの資料 (x86proved の `SPred.v` のコメント) が書いている。もう一つの出どころの Reynolds (2002) は、その部分を[読んだ](#読んで分かったこと)。 | 問い 2 |
| Dang ほか (2011)、Matheja (2020)、Schwerhoff & Summers (2015)、Hobor & Villard (2013)、Bannister ほか (2018) の本文 | 本文を開けていない。Dang ほか (2011) は、分離論理を代数で扱う。Matheja (2020) は、Fesefeldt ほか (2022) が、分離含意の法則の出どころとして引く。Schwerhoff & Summers (2015) は、分離含意のフットプリントを扱うと、検索の結果の要約にある。Bannister ほか (2018) は、証明のコード (l4v) だけを読んだ。分離含意のフレームの規則の逆向きを、条件を付けて言う文があるかどうかは、分からない。 | 問い 2 |
| Moran & Sands (1999)、Gustavsson & Sands (1999, 2001) | 1999 年の Gustavsson & Sands は要旨だけを、ほかは Schmidt-Schauß & Dallmeyer (2018) による説明だけを読んだ。必要呼びの言語で、時間と領域を悪くしない変形を調べている。1999 年の要旨は、「一度しか使わない」ことを言う型で導いた束縛を展開しても、時間も領域も悪くならないことを証明した、と書いている。 | 問い 4 |
| Krishnaswami, Pradic, Benton (2015) | 本文を開けていない。Ahman (2017、arXiv:1710.02594) の関連研究の節の説明と、検索の結果の要約だけを読んだ。どちらの種類の型も、線形でない変数にだけ依存でき、場所の中身の型を変える書き換えを表せる、と説明されている。モデルの定理が、型の付いた項の停止まで言うかどうか、場所の型が、純粋な値に依存する対を扱うかどうかは、分からない。 | 問い 3 |
| Xi (2007) | 本文を開けていない。題から、Xi (1998) の内容を扱う雑誌論文とみられる。保守的な拡張の定理は、もとの二つで読んだ。参照のある言語について、もとの二つより広いことを言うかどうかは、分からない。 | 問い 3 |
| Xi (2000)、Rondon, Kawaguchi, Jhala (2010)、Smith, Walker, Morrisett (2000) | 本文を開けていない。Rondon ほか (2010) は、検索の結果に出た要旨の文だけを、ほかは、引いている論文の説明だけを読んだ。欄の型が、同じ構造体の、書き換えられるほかの欄の値に依存するとき、欄を一つずつ書き換えてから、もとの型に戻す規則があるかどうかは、分からない。 | 問い 3 |
| Sammler ほか (2021) と Gäher ほか (2024) の証明のコード | 開いていない。置いてあるサイト (gitlab.mpi-sws.org) に、作業に使う環境からつながらない。タグの付いた共用体や、列挙型について、タグを書き換える規則があるかどうかは、分からない。論文の本文と付録では、語で探した範囲では、その規則は見つからなかった。 | 問い 3 |
| Matsushita & Tsukada (2025) の本文 | 証明のコードの一部だけを読んだ。型の付いた項の停止を、本文が、どの範囲の言語について述べているかは、確かめていない。 | 問い 3 |
| Hance ほか (2026)、Nanevski ほか (2006)、Balabonski ほか (2016)、DeLine & Fähndrich (2001)、Freeman & Pfenning (1991)、Gordon ほか (2013) | 本文を開けていない。2026-12-29 に、文献役が、近いかもしれない文献として名前を挙げただけである。一つ目は VerusBelt の論文、二つ目は Hoare 型理論、三つ目は Mezzo の雑誌版、四つ目は Vault の論文である。六つ目は、参照に付けた述語が、書き換わる別の場所に依存する場合を扱うと見られる。 | 問い 3 |
| Calcagno, O'Hearn, Yang (2007)、Ligatti, Blackburn, Nachtigal (2017) | 本文を開けていない。はじめのものは Raza & Gardner (2009) の説明だけを、二つ目は Chen ほか (2017) の説明だけを読んだ。どちらも、十分な条件が必要でもあることを、一般の形で言うと見られる。一つ目は、ある仕様を満たす局所的な操作がどれも別の仕様も満たすための条件、二つ目は、部分型を、壊れるプログラムを出さずにはこれ以上広げられないことである。型の付いたプログラムだけを考えたときの文があるかどうかは、分からない。 | 問い 3 |
| Danielsson の草稿 (Dependent lenses)、Johnson, Rosebrugh, Wood (2012)、Bancilhon & Spyratos (1981) | 本文を開けていない。検索の結果の要約か、ほかの文献の説明だけを読んだ。依存する対の第一成分へのレンズがあることと、型の族が一定であることが、ある意味で同じだという文があるかどうかは、分からない。 | 問い 3 |
| CN の論文 (2023)、Steel と Pulse の、依存する対の分離論理の結合子 (`vdep`) | 本文を開けていない。検索の結果の要約だけを読んだ。第一成分か、タグだけを書き換えたあと、第二成分の資源を取り直すことを求めるかどうかは、分からない。 | 問い 3 |
| 言語の仕様と、処理系の文書 (Ada 83 の判別子、ISO 7185 の Pascal の可変部、Nim の判別子、Cyclone のタグ付き共用体、Clang の `__counted_by`) | 本文を開けていない。検索の結果の要約だけを読んだ。タグか個数だけを書き換える代入を、禁じるか、条件を付けるか、残った中身を使えなくするかは、確かめていない。 | 問い 3 |

次の文献も、要旨か、ほかの文献による説明だけを読んだ。
Abel ほか (2023)、Kovács (2024)、Marshall ほか (2022)、Boisseau & Gibbons (2018)、Pédrot & Tabareau (2020)、Atkey (2018)、McBride (2016)、Jung ほか (2018b)、Wadler (1990)、Stam (1999)、Xi (2003)、Leroy (2009)。
Racordon ほか (2022) は、同じ著者の 2021 年の予稿 (arXiv:2106.12678) だけを読んだ。
O'Connor ほか (2021) は、2016 年の版 (arXiv:1601.05520) だけを読んだ。
Vezzosi ほか (2019) の本文は、今回の調査では開いていない。
arXiv にない 1990 年代から 2000 年代の文献は、ほかにも読めていないものがある。

## 読んで分かったこと

[#6](https://github.com/seiei-sogen/sankhata-theory/issues/6) の調査と、そのあとの研究の周で、本文か公開された証明を読んだ文献のうち、主なものを書く。[四つの問い](questions.md)の表で引く文献の、すべてではない。

| 文献 | 分かったこと | この文書での扱い |
|---|---|---|
| Matsushita ほか (2022) | 予言の意味を、予言変数への割り当ての上の関数で与える。借用を手放す規則と、ライフタイムを終える規則の命令は空である。 | 予言の意味のモデルは、既知とした。分離論理を使うものがこの論文に、使わないものが RustHorn (Matsushita ほか 2020、定理 1) にある。 |
| Matsushita (2023) 7.2.2 節、Matsushita & Tsukada (2025) の証明コード | 借用を分ける一般の規則がある。規則は、後方関数の形の関数 `f` を引数に取り、予言どうしの等式と、持ち主へ戻す分離含意を結ぶ。 | 焦点と分離含意に分ける補題の形は、既知とした。残るのは、`f` が翻訳の作る後方関数と一致することと、両方を普遍性から出すことである。 |
| Lorenzen ほか (2024) | 空き枠を値として持つと、同じ場所に違う型の値を書ける。確保しないことについての定理はない。 | 書き換えで中身の型を変えられるようにする根拠になった。 |
| Glover & Hoffmann (2026) | 要素がセルを含まないリストについて、多項式時間で計算でき、長さを増やさない関数は、どれも LFPL の項で書ける。等しさは、決めた表現の上の等しさである。 | 「確保しないことと、大きさを増やさないことが同じ」という形は、これが先である。 |
| Haziza ほか (2016) | 解放したポインタを使わないプログラムでは、アドレスを再利用する意味論と、再利用しない意味論が、有効なポインタの上で一致する。 | アドレスの再利用の問題は、既に答えがある。 |
| Kim ほか (2025) の証明コード | 整数のアドレスだけで動く機械が、ブロックに番号を付ける機械を詳細化する。ブロックの番号は使い回さない。元のプログラムが安全なことを仮定する、一方向の定理である。論文の本文は読んでいない。 | アドレスを再利用する機械へ移す定理は、機械化されたものもある。 |
| Wagner ほか (2025) の[第三者による Lean の形式化](https://github.com/empath-nirvana/bolo-formalization) | 借用を扱う分離論理を使って、`1` 型の閉じた項には、空のヒープから始めて空のヒープで終わる実行があることを示す。証明されているのは、印刷された規則と機械を一部直した版についてである。 | 借用を扱い、メモリリークがないことまで保証する分離論理は、既知とした。 |
| Ho ほか (2024) 補遺 B | ヒープを持つポインタ言語では、借用を終えても状態が変わらない。 | 借用を終えるのに命令が要らないことは、機械の側の定理としても先にある。 |
| Ho & Protzenko (2022)、Ho ほか (2024)。どちらも arXiv の版の本文の全体 | 2022 年の論文は、後方関数を、ライフタイムの変数ごとに一つ作る (4.3.3 節)。包含の関係のあるライフタイムは、本文に出てこない。定理はない。2024 年の論文には、後方関数という語が出ない。定理は、どれも、記号的な意味論と、ポインタの言語までの実行どうしを関係づける。一つの呼び出しの領域を終える順については、規則も例もない。 | 後方関数への翻訳の正しさは、未解決と明記されている、とした。 |
| Aeneas の実装のコメント (`src/llbc/RegionsHierarchy.ml`、`src/interp/Interp.ml`。main ブランチを 2026-12-23 に取得)。Ho (2024) の 10.1.3 節 | 実装は、領域の組に「親」(その組が長生きする相手の組) を持たせる。長いほうの領域の後方関数は、親を先に終える。返す値は、ほかの領域で返された値に依りうる。親のある場合の一部は、まだ扱えない、と書いてある。静的な領域については、順が効くかどうかを署名から控えめに判定し、本当に効くかどうかは本体での借用の流れによる、と書いてある。博士論文は、包含の関係のない二つの領域について、"the two regions are completely independent" と書く。どれも、定理ではない。 | 二つのライフタイムの言語 ([`TwoLifetimes`](../SankhataTheory/TwoLifetimes.agda)) の純粋な意味の形は、既知とした。どちらの順でも終えられることの必要十分な条件は、見つからない、とした。 |
| Matsushita ほか (2020)、Matsushita ほか (2021)。本文の全体 | 定理 1 は、2020 年の版では、ライフタイムの引数を持たない関数に限る。雑誌版では、引数と結果の型が可変参照を含まない関数に広げてある。短いライフタイムでの借り直しは、今の値と最後の値の対の付け替えとして翻訳され、ライフタイムは翻訳に現れない。証明は、スタックの全体にわたるライフタイムの順序を、不変条件に使う。 | 可変参照を受け取るか返す関数については、この定理は何も言わない、とした。 |
| Jung ほか (2018a) と Matsushita ほか (2022) の、Coq の証明コードの、第三者による写し。補題の文だけ | RustBelt のライフタイム論理の補題 `rebor` は、長いライフタイムの借用から、短いライフタイムの借用と、短いライフタイムが終わったら長い借用を返す更新を作る。RustHornBelt の補題 `tctx_reborrow_uniq` は、同じことを、予言の付け替えとして述べる。 | 長い参照を短い参照として借り直す規則は、既知とした。 |
| Simmons & Kissinger (2022) の 6 節と付録 E、Kissinger & Uijlen (2019) の 6 節 | 因果の構造の理論では、片方向にだけ信号を送れる過程の型を、両方の向きで持つ過程の集合が、テンソル積の型の集合と一致する (2022 年の Theorem 35)。証明は、足し算のある圏での基底と、状態のアフィン結合を使う。一階の系では、テンソル積の型は、信号を送らない過程とちょうど一致し、片方向の過程は、櫛の型とちょうど一致する (2019 年の Theorem 6.2、Theorem 6.4)。 | 「両方の順で成り立つことと、独立であることが同じ」という形は、既知とした。ヒープの断片の上では、順に使う形では、精密さと余地のもとで成り立ち (`both-apart`)、櫛の形では成り立たない (`comb-both-apart-fails`)。 |
| CFML、VST、Iris の証明のコード。補題の文だけ (CFML の `lib/coq/LibSepFunctor.v`、VST の `msl/wand_frame.v` と `msl/log_normalize.v`、Iris の `iris/bi/derived_laws.v` の第三者による写し。2026-12-23 に取得) | 分離含意のフレームの規則がある。CFML の `hstar_hwand` は、`(H1 \-* H2) \* H3 ==> H1 \-* (H2 \* H3)` である。VST の `wand_frame`、Iris の `wand_frame_l` も、同じ形である。分離含意をつなぐ規則 (Iris の `wand_trans`、VST の `wand_frame_ver`) もある。逆向き (順に使える断片が、別々に分かれる) の補題は、読んだファイルにはなかった。 | 別々の二つの分離含意が、どちらの順にも順に使えること (`apart-both`) と、順に使える断片が櫛の形でも使えること (`seq-comb`) は、既知とした。 |
| Dardinier ほか (2022) の 2.4 節、3.1 節、4 節、7 節 | 分離含意 `A −∗ B` を成り立たせる断片を、その分離含意のフットプリントと呼ぶ。フットプリントは、一つに決まらない。"In general, there may be multiple valid footprints for a magic wand A−∗B." (2.4 節) 二つの分離含意を一つの断片から分けて取り出す規則は、読んだ節にはなかった。 | 片方の順に使える断片が別々に使える条件を調べる前に、読んだ。フットプリントが一つに決まる条件を言う定理は、読んだ節にはなかった。 |
| VST の `msl/predicates_sl_simple.v`、AFP の `Separation_Algebra.thy` (Klein & Kolanski 2012)、seL4 の l4v の `Extended_Separation_Algebra.thy`、x86proved の `SPred.v` の写し。補題と定義の文だけ (2026-12-23 に取得) | 述語を満たす断片が、あっても一つであることに、名前がある。AFP と l4v では `strictly_exact` で、述語を満たす二つの断片は等しい、という定義である (`Separation_Algebra.thy` の「Strictly exact assertions」の節)。VST の `superprecise` は、比べられる二つの断片に限った定義である。VST の `ewand_sepcon2` は、存在の側の分離含意 `ewand` について、`superprecise` な述語を、仮定つきで外に出す ("ewand P (Q * R) \|-- ewand P Q * R")。全称の側の分離含意について、フレームの規則の逆向きを言う補題は、読んだファイルにはなかった。 | 片方の順に使える断片が別々に使える条件 (`one-apart-no-common`) の、いちばん近い補題として書いた。「満たす断片が、あっても一つである」は、strictly exact に当たる。 |
| Reynolds (2002) の 3 節の終わり | strictly exact な述語 (満たす断片が、あっても一つである述語) は、Yang が取り出した類だと書く。使い道として、`q` が strictly exact なら `(q ∗ true) ∧ p ⇒ q ∗ (q −∗ p)` が成り立つことを挙げる。domain-exact は、満たす断片の定義域が一つに決まる述語である。 | 満たす断片が、あっても一つである述語の呼び名は、本文で確かめた。二つの分離含意を、別々に分ける文は、この節にはない。 |
| AFP の `Separation_Algebra.thy` (VST と AFP を並べた、上の行と同じ写し)。Jung ほか (2018a) の Coq の証明コードの `lifetime_sig.v` の、第三者による写し。Ayoun ほか (2025) の拡張版 (arXiv:2403.15122v3) の本文の一部。補題の文と、語の当たった行だけ | strictly exact な述語は、分離積で保たれる (`strictly_exact_sep_conj`)。strictly exact な述語 `Q` を含む断片が `P` を満たすなら、その断片は、`Q` を満たす部分と、`Q` を渡すと `P` を返す分離含意を満たす部分に分かれる (`strictly_exact_conj_impl`)。RustBelt のライフタイム論理の、借用を作る規則 `bor_create` は、借用と、ライフタイムの終わりに中身を返す更新を、借用ごとに一つずつ作る。中身の述語に、条件はない。Ayoun ほか (2025) は、検証器の仕様に書けるライフタイムが、一つまでであると断っている ("Gillian-Rust can reason about at most one lifetime in specifications")。 | ライフタイムの終わりに返す述語を満たす断片が、あっても一つであること (`owed-exact`) の土台として書いた。後方関数が分かれる関数の実行が、別々の二つの分離含意を残すこと (`split-either-copy`) と同じ文は、これらには、見つからなかった。 |
| Jung ほか (2018a) の Coq の証明コードの、型付けの部分の、第三者による写し (SkySkimmer/lambda-rust。2026-12-23 に取得)。型文脈の解釈と、ライフタイムを終える補題と、借り直しの補題の、文だけ | 型文脈の要素のうち、ライフタイム κ で止められたもの (p ◁{κ} ty と書く) は、κ が終わったら所有を返す更新を、要素ごとに一つ持つ。κ を終える補題 (クラス UnblockTctx の二つのインスタンス) は、κ で止められた要素だけを戻し、ほかの要素には触れない。借り直しの補題 tctx_reborrow_uniq は、長い κ の借用から、短い κ' の借用と、κ' で止められた κ の借用を作る。入れ子の形を、別々の二つに分ける補題は、文献役の読んだファイルにはなかった。後方関数も、指す先の型についての条件も、出てこない。写しが公式の版と同じかどうかは、確かめていない。 | 型の条件をライフタイムごとに弱めた形 (`split-either-at`) の、いちばん近いものとして書いた。同じ文は、これには、見つからなかった。 |
| Cao ほか (2019) の arXiv の版 (arXiv:1909.08789v1) の 2.4 節 | 全称量化した分離含意についての規則を、五つ挙げる。二つの分離含意を横につなぐ規則 (WANDQ-FRAME-HOR) と、縦につなぐ規則 (WANDQ-FRAME-VER) は、別々の二つの分離含意を、一つにまとめる向きである。一つの分離含意を、別々の二つに分ける規則は、2.4 節にはない。2.4 節のほかは、文献役が、語で検索しただけである。 | 入れ子の分離含意を、別々の二つに分ける文 (`split-rest-at`) とは、向きが逆である。 |
| Hance ほか (2023) の拡張版 (arXiv:2309.04851v1) の、3.3 節の直前の二つの段落と、付録 B.4.1 | 共有して貸す命題を弱める規則 (Guard-Implies) と、連言の規則 (Guard-And) は、行き先の命題が point proposition (資源一つの所有か、それらを結んだ形の命題。規則の名前は PointProp-Own と PointProp-Sep) のときに限って置かれている。条件を外した規則には、反例がある (付録 B.4)。B.4.1 の反例は、行き先に、選言の形の命題を取る。ライフタイムは、出てこない。分離含意を分ける文でもない。付録の B.4.2 から先と、健全性の証明は、読んでいない。 | 条件を、要る所にだけ付ける形の先例として、近い。point proposition は、命題の形で決めてあり、「満たす断片が、あっても一つである」(`Exact`) とは、定義が違う。 |
| Batz ほか (2019) の 3 節と 4 節の一部、Fesefeldt ほか (2022) の付録の補題 A.3 から A.5 | Batz ほか (2019) は、最弱事前条件のフレームの規則の逆が成り立たないことを、反例で示す。"Hence, there is no converse version of the frame rule for a conservative extension of SL." (4 節) 反例は、分離含意に渡す領域を、フレームの側が要る形である。満たす断片の占める番地が一つに決まる述語を、domain-exact と呼ぶ (3 節。Reynolds 2002 にならった呼び名だと書いてある)。Fesefeldt ほか (2022) の補題 A.3 の式 (24) は、分離含意のフレームの規則で、逆向きはない。 | 渡せる断片が一つだけのときの反例 (`one-apart-no-clash-fails`) は、Batz ほか (2019) の反例と同じ形だと読める。ただし、言っている文は違う。 |
| Prusti の実装 (`prusti-encoder/src/encoders/impure/fn_wand.rs`。viperproject/prusti-dev の master ブランチを 2026-12-23 に取得)。Grannan ほか (2025) の 5 節 | 実装のコメントは、分離含意は、その行き先がすべて終わってから、もとを返す、と書く。結果の中の借用が、別々に終わるのに、共通の引数に依る関数は、扱わないと断る。論文ではない。 | このリポジトリの `After` (入れ子の分離含意) は、その形の関数 (`halves`) を、短いほうから終える順で扱う。別々の分離含意で足りるのは、両方の順の仕様が成り立つときである (`both-runs`)。 |
| Riley (2018) 2.1 節 | optic の構成は、厳密な対称モノイダル圏に、余単位の射を自由に足す。厳密でない場合は、今後の課題とされている。 | 「借用は何の普遍性か」の、純粋な側の答えの一つである。 |
| Lorenzen ほか (2023) | 再利用できる領域を、大きさごとの資源として型で数える。型の付いた関数がヒープの大きさを変えないことを示す。どの関数が書けるかについての定理はない。 | 領域に大きさがあるときの特徴づけで、大きさごとに数える根拠になった。 |
| Fähndrich & DeLine (2002) 2 節、3.3 節 | 借りている間だけ中身の型を変えてよく、終わりに元の型へ戻す。貸し借りの構文は `let` と同じように動く。健全性の定理はない。 | 借用を終えるのに命令が要らないことの、早い先例である。読み取り専用の借用では、Wadler (1990) の `let!` のほうが早い。 |
| Benton & Tabareau (2009) | 型が付くことだけから、割り当て器の返すアドレスが結果を変えないことを、Coq で示す。ヒープの値の解放は扱わない。 | 「型の付いた項の結果は割り当て器によらない」という形は、これが先である。 |
| Atkey (2011) | ヒープの断片とコストの組が、一つの分離代数になる。コストの上界を言う。データ構造の要素ごとに、使ってよい資源を結び付けて書ける (これは要旨で読んだ)。 | ヒープの断片とコストを一つの代数で数えることは、既知とした。足場の機械では、この組で、確保の回数をちょうど数えた (`Credits`)。 |
| Barthe ほか (2021) の証明コード | もとのプログラムの分岐ごとの実行回数から、x86 の命令の実行回数の上界を出す。関数の展開も証明に入る。 | 問い 4 の「見つからない」の行に、近いものとして書いた。 |
| Gadouleau & Riis (2011)、Engelfriet ほか (2019) | Gadouleau & Riis (2011) は、固定長の配列の上のどの写像も、余分な記憶なしに、成分を一つずつ書き換えて計算できることを示す。Engelfriet ほか (2019) は、決定性の木歩行型の木変換器を合成して書ける変換のうち、出力の大きさが入力の定数倍で抑えられるものを、同じ節点を同じ状態で二度訪れない変換器で特徴づける。 | 大きさの条件と、書き方の制限とが一致するという形は、後者が先である。どちらも、確保の回数は扱わない。 |
| Baumeler & Wolf (2016)、Baumeler ほか (2019)、Leitherer ほか (2026)、Wilson (2026) | 決まった順のない過程を調べている。どの局所的な関数と合わせても値が一つに決まるのに、だれも最初になれない、三者の例がある。二者ではこうした例はない。有限の場合には、相手の範囲をここまで広げても、矛盾しないものは変わらない。 | どの関数とも矛盾しない呼び出し側が、順に動かせるとは限らないことの、既知の例である。借用か予言に結び付けた文献は、読んだ範囲では見つからない。 |
| Kissinger & Uijlen (2019)、Simmons & Kissinger (2024) | 有限の確率的な過程と量子の過程では、向こう側のどの過程とも正しくつながることが、出力があとの入力に左右されないことと同値である。 | 参照を返す関数で、予言の関係が後方関数の組に限られるという定理は、有限の場合にはここから出る。 |
| Adámek ほか (2020) | 逆像を保つ集合の関手では、再帰の方程式がいつもちょうど一つの解を持つことと、整礎であることが同値である。 | 値が一つに決まるプログラムの特徴づけは、既知の定理の言い換えである。 |
| Atkey (2024) | データの大きさと計算の手間を、一つのモノイドに入れる。機械は型のない λ 計算である。 | 問い 4 にいちばん近い。残るのは、大きさをヒープの断片に替えて、C 水準の機械に下ろすことである。 |
| Lehmann ほか (2023) の 1 節、2.2 節、2.3 節、3 節、7 節 | Flux では、強い参照 `&strg` を取る関数の署名に、返したときの場所の型を書く (図 3)。核の計算では、強いポインタへの代入が、場所の型を書き換える (図 8 の T-ass-strg)。型の添字は、整数、真偽値、場所の、証明の層の値である (図 6)。定理 3.1 は、進行と保存の形の健全性である。 | 借りたときと返したときの場所の型を、両方書く形は、既知とした。依存する型付けの手続きの判定 `HasCmdD` は、この形である。 |
| Sammler ほか (2021) の 1 節、2 節、4 節から 9 節の一部と、付録 | RefinedC では、構造体の欄の型が、隣の欄に入っている値で決まってよい。長さの欄を書き換える関数の仕様に、返したときの構造体の型を書く (図 1)。型の意味は Iris の述語で、型付けの規則は、その上の補題である。共用体の型付けの規則は、付録になかった。 | 長さの欄を書き換えて、隣の欄ごと添字を替える例は、既知とした。 |
| Gäher ほか (2024) の 1 節、3.1 節、3.2 節、4.2 節、5 節、6 節と 7 節の一部と、付録 | 所有するポインタなら、中身の型を変える書き換えができる。可変参照ではできない (1 節)。定理 5.1 は、型の付いた閉じたプログラムが、未定義の動作もパニックも起こさないことを言う。停止は言わない。和の型の型付けは、付録になかった。 | 型の意味を述語で定めて、安全に動くことを示す形は、既知とした。停止と確保の回数は、この論文にはない。 |
| Jung ほか (2018a) の 7 節と付録、Jung (2020) の 9 章と 11.1 節の一部 | 定理 7.1 と 7.2 は、型の付いたプログラムに、動けなくなって終わる実行がないことを言う。停止は言わない。和への代入の規則は二つある。タグだけを書く規則 (S-sum-assgn-unit) は、新しいタグの中身の型が、空の積であることを求める。もう一つの規則 (S-sum-assgn) は、新しいタグの中身の型を持つ値を、タグと一緒に書く。存在の命題の全体を借りていれば、返すときに、証人を選び直せる (Jung 2020、11.1 節)。 | 条件のない書き換えの規則は、ここにもない。新しい第二成分の値を、終わってから選ぶ形 (`keepsSuffices`) に近い規則として書いた。 |
| Fu & Xi (2023) の 1 節、2 節、7.1 節の後半、8 節、9.2 節、11.2 節、12 節 | TLL では、型は、線形な型のプログラムに、計算に関わらない形で依存できる。型と証明は、実行の前に消える。ヒープの意味論では、線形なセルは、読むと解放される。その場の書き換えも、借用もない。論理の層の強正規化は、その層を Martin-Löf の型理論に写して示す (7.1 節、定理 5)。 | 問い 3 の捨てる条件が言う方法である。依存する型付けも、型と純粋な値を、導出の中だけに置く。 |
| Pottier & Protzenko (2013) の 1 節、2.1 節、3.1 節、3.2 節、5.1 節 | Mezzo では、欄を書き換え、タグを書き換えて、型を畳み直す (図 1、図 8)。タグだけを書き換える規則 WRITETAG (図 4) は、新しい型の値になったとは言わない。もとの型に戻すのは、別の規則 FOLD (図 6) である。ごみ集めを使う。確保の回数は言わない。 | `unboxInPlace` の手順の先例として書いた。 |
| Walker & Morrisett (2000) の拡張版の 2.1 節、3 節 | タグを、値が一つしかない型で表し、タグごとに中身の違う領域を、和の型で書く。欄への代入は、欄の型を替えてよい。そのあとで、和や、存在や、再帰の型に戻す操作があり、実行のときには何もしない。 | 型を替える書き換えのあとに、証明の層だけで型を読み替えることは、既知とした。 |
| Campos & Vasconcelos (2018) の 2.2 節の一部、3.1 節、3.3 節、4 節の定理の文 | 欄の型が、ほかの欄の値に依存する、書き換えのできるオブジェクトの言語である。欄を書き換えたあとに、ほかの欄の型が合うことを確かめ直す (図 9 の T-Assign)。欄のオブジェクトのメソッドを呼んだあとも、同じである (T-Call)。メソッドの引数の型には、呼ぶ前と後のオブジェクトの型を書く (3.1 節、図 10 の T-Method)。 | 残った成分についての条件を付けて、書き換えを許す形は、既知とした。 |
| Thiemann & Vasconcelos (2019) の 2.3 節、4 節の図 5 から図 7。Brady (2021) の 4.3 節 | タグと、タグで型が決まる線形な値との対を分解し、枝ごとに等式を仮定して、隣の型を絞る (Thiemann & Vasconcelos の図 7 の Lab-E と Sigma-G。Brady の `Res`)。 | `freeTagged` に型が付くこと (`freeTaggedTyped`) は、この技法の一つの例である。 |
| Xi (1998) の 4.1 節の終わりと 7.4 節、Xi & Pfenning (1999) の定理 4.6、Mandelbaum ほか (2003) の 3.6 節、Morris (2016) の 4.4 節 | Xi (1998) の定理 4.1.14 と、Xi & Pfenning (1999) の定理 4.6 は、値に依存する型を足した型付けが、もとの型付けの保守的な拡張であることを言う。Mandelbaum ほか (2003) の定理 7 は、もとの型の付いた項に、自明な精密化のもとで、精密化した型が付くことを言う。Morris (2016) の定理 9 は、もとの体系で型の付く項が、広げた体系でも型が付くことを言う。確保の回数は言わない。 | 足場の型付けが、依存する型付けに含まれること (`conservative`) の形は、既知とした。 |
| Raza & Gardner (2009) の 2.2 節 | 小さい仕様を満たす局所的な関数が、どれも、大きい仕様も満たすのは、小さい仕様を満たすもののうち、いちばん広い関数が、大きい仕様を満たすとき、そのときに限る (補題 2.19)。 | `keepsSuffices` と `keepsNeeded` の、一般の形は既知とした。考える計算を、型の付いた手続きに限っても条件が必要であることは、この補題からは出ない。 |
| Cao ほか (2019) の 7 節、Chen ほか (2017) の 1 節、Franconi & Guagliardo (2012) の 3 節 | Cao ほか (2019) の規則 RAMIF Q は、部分だけを触る手続きの仕様から、全体の仕様を出す。前提は、残りが、返ってきた部分と合わせて新しい全体になる、という分離含意である。Chen ほか (2017) の定義 1.1 は、セッション型の部分型が、壊れないことをちょうど言い当てるという性質である。Franconi & Guagliardo (2012) の定理 5 は、データベースの view の更新が翻訳できることと、更新のあとの状態が制約を満たすことが同じだと言う。 | 十分の向きと、別の設定での、ちょうどの条件の先例として書いた。 |
| Li & Zhang (2017) の 5.2 節と定理 2、Xi & Harper (2001) の 1 節 | Li & Zhang (2017) は、変数の機密の等級が別の変数の値で決まるとき、決める側だけを書き換えると壊れるプログラムを挙げ (図 6)、直す条件と、健全性の定理を述べる。Xi & Harper (2001) は、長さが `x` の配列について、`x` を書き換えると、配列の型だけが変わる、と指摘する。 | 条件のない書き換えが壊れることの先例として、[潰れた予想](candidates.md#反例を-agda-で示したもの)に書いた。 |
| Vekris ほか (2016) の 2.2.3 節と 3.2 節、Toman ほか (2020) の 3.1 節と 4.3 節 | Vekris ほか (2016) では、代入できるのは可変の欄だけで、型の精密化は、不変の欄にしか依らない。Toman ほか (2020) では、型の精密化は、メモリの中身を指さない。 | 依存される側の書き換えを、禁じる形である。 |
| Nakano (2019) の 1 節と 2.2 節 | レンズの法則のあいだの含意をまとめる。書いた値を読み出せること (PutGet) から、書き戻しが、書き込む値について単射であること (PutInjectivity) が出る ("the (PutGet) law implies (PutInjectivity)")。 | `splits-clean` の証明の仕組みは、既知とした。結果に残った借り直した参照に返した値は、長いほうの後方関数の返す値から読み出せるので、長いほうの後方関数は、その値に依る。論文には、ライフタイムも、印も、出てこない。 |
| Xiao (2024) の 3 章と、4.1.2 節、4.2 節の一部 | 分離含意を、渡す断片がいくつもある形に広げた結合子 hyperwand を扱う。wand separation (定義 3.6) は、つながっていない二つの部分からなる hyperwand が、分離積で分けられることをいう。二つの定義が、これを満たす ("Fixed-fixed hyperwands satisfy wand separation." 定理 4.3。"Fixed-self hyperwands satisfy wand separation." 定理 4.6)。定理 4.1 から 4.3 は、機械化していないと書いてある。 | `split-either` にいちばん近い文献とした。条件は、断片のつながり方についてのもので、純粋な意味の後方関数が分かれることではない。 |
| Jung (2020) の 11.2 節と 11.6 節のはじめ | 借り直しは、短いライフタイムが終わったあとに、もとの借用を取り戻す手段を与える ("Unlike shortening, reborrowing provides an inheritance to regain the initial full borrow after the shorter lifetime has ended.")。借り直しのないモデルでは、ライフタイムを互いに独立と考えてよい ("The restricted model is simpler because without reborrowing, we can think of each lifetime as entirely independent of all the others.")。 | `clean-splits` に近い説明とした。モデルの説明で、後方関数についての定理ではない。 |

## 参考文献

- Abel, Danielsson, Eriksson. A Graded Modal Dependent Type Theory with a Universe and Erasure, Formalized. ICFP 2023.
- Aberlé. Foundations of Substructural Dependent Type Theory. arXiv:2401.15258, 2024.
- Acín, Fritz, Leverrier, Sainz. A Combinatorial Approach to Nonlocality and Contextuality. Communications in Mathematical Physics, 2015. arXiv:1212.4084.
- Adámek, Milius, Moss. On Well-Founded and Recursive Coalgebras. FoSSaCS 2020.
- Ahman. Fibred Computational Effects. arXiv:1710.02594, 2017 (関連研究の節の一部だけを読んだ)。
- Ahman, Fournet, Hriţcu, Maillard, Rastogi, Swamy. Recalling a Witness: Foundations and Applications of Monotonic State. POPL 2018. arXiv:1707.02466.
- Ahmed, Fluet, Morrisett. L³: A Linear Language with Locations. Fundamenta Informaticae, 2007.
- Astrauskas, Müller, Poli, Summers. Leveraging Rust Types for Modular Specification and Verification. OOPSLA 2019.
- Astrauskas, Bílý, Fiala, Grannan, Matheja, Müller, Poli, Summers. The Prusti Project: Formal Verification for Rust. NFM 2022 (本文は、一部を読んだ)。
- Atkey. Amortised Resource Analysis with Separation Logic. LMCS 2011.
- Atkey. Polynomial Time and Dependent Types. POPL 2024.
- Atkey. Syntax and Semantics of Quantitative Type Theory. LICS 2018.
- Ayoun, Denis, Maksimović, Gardner. A Hybrid Approach to Semi-automated Rust Verification. PLDI 2025.
- Azevedo de Amorim, Hriţcu, Pierce. The Meaning of Memory Safety. POST 2018.
- Bakst, Jhala. Predicate Abstraction for Linked Data Structures. arXiv:1505.02298, 2015.
- Balabonski, Pottier, Protzenko. The Design and Formalization of Mezzo, a Permission-Based Programming Language. ACM TOPLAS, 2016 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Bancilhon, Spyratos. Update Semantics of Relational Views. ACM TODS, 1981 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Bannister, Höfner, Klein. Backwards and Forwards with Separation Logic. ITP 2018 (題と年は、検索の結果による。本文は開けていない。証明のコードは、seL4 の l4v の `Extended_Separation_Algebra.thy` で読んだ)。
- Barthe, Grégoire, Laporte, Priya. Structured Leakage and Applications to Cryptographic Constant-Time and Cost. CCS 2021.
- Batz, Kaminski, Katoen, Matheja, Noll. Quantitative Separation Logic: A Logic for Reasoning about Probabilistic Pointer Programs. POPL 2019. arXiv:1802.10467.
- Baumeler, Costa, Ralph, Wolf, Zych. Reversible Time Travel with Freedom of Choice. Classical and Quantum Gravity, 2019. arXiv:1703.00779.
- Baumeler, Wolf. The Space of Logically Consistent Classical Processes without Causal Order. New Journal of Physics, 2016. arXiv:1507.01714.
- Benton, Hofmann, Nigam. Proof-Relevant Logical Relations for Name Generation. LMCS 2018.
- Benton, Tabareau. Compiling Functional Types to Relational Specifications for Low Level Imperative Code. TLDI 2009.
- Bernardy, Boespflug, Newton, Peyton Jones, Spiwack. Linear Haskell: Practical Linearity in a Higher-Order Polymorphic Language. POPL 2018. arXiv:1710.09756.
- Birkedal, Yang. Relational Parametricity and Separation Logic. LMCS 2008.
- Boisseau, Gibbons. What You Needa Know about Yoneda: Profunctor Optics and the Yoneda Lemma. ICFP 2018.
- Boisseau, Nester, Román. Cornering Optics. arXiv:2205.00842, 2022.
- Borkowski, Vazou, Jhala. Mechanizing Refinement Types. arXiv:2207.05617, 2022.
- Boykett, Kari, Salo. Strongly Universal Reversible Gate Sets. arXiv:1602.04967, 2016.
- Brady. Idris 2: Quantitative Type Theory in Practice. arXiv:2104.00480, 2021.
- Brotherston, Gorogiannis, Kanovich. Biabduction (and Related Problems) in Array Separation Logic. CADE 2017.
- Burckel, Gioan, Thomé. Computation with No Memory, and Rearrangeable Multicast Networks. arXiv:1310.5380, 2013.
- Calcagno, O'Hearn, Yang. Local Action and Abstract Separation Logic. LICS 2007 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Campos, Vasconcelos. Dependent Types for Class-Based Mutable Objects. ECOOP 2018.
- Cao, Wang, Hobor, Appel. Proof Pearl: Magic Wand as Frame. arXiv:1909.08789, 2019.
- Capriotti, Danielsson, Vezzosi. Higher Lenses. LICS 2021.
- Chen, Dezani-Ciancaglini, Scalas, Yoshida. On the Preciseness of Subtyping in Session Types. LMCS 2017. arXiv:1610.00328.
- Chen, Long, Xie. A Calculus for Borrowability. arXiv:2611.31798, 2026.
- Choudhury, Eades, Eisenberg, Weirich. A Graded Dependent Type System with a Usage-Aware Semantics. arXiv:2011.04070, 2021.
- Chugh, Herman, Jhala. Dependent Types for JavaScript. arXiv:1112.4106, 2012.
- Condit, Harren, Anderson, Gay, Necula. Dependent Types for Low-Level Programming. ESOP 2007.
- Cook, Ghentiyala, Mertz, Pyne, Sheffield. The Structure of In-Place Space-Bounded Computation. arXiv:2510.12005, 2025.
- Dal Lago, Hofmann. Quantitative Models and Implicit Complexity. FSTTCS 2005.
- Dang, Höfner, Möller. Algebraic Separation Logic. Journal of Logic and Algebraic Programming, 2011 (題と年は、検索の結果による。本文は開けていない)。
- Dardinier, Parthasarathy, Weeks, Müller, Summers. Sound Automation of Magic Wands. CAV 2022. arXiv:2205.11325.
- DeLine, Fähndrich. Enforcing High-Level Protocols in Low-Level Software. PLDI 2001 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Denis, Jourdan, Marché. Creusot: A Foundry for the Deductive Verification of Rust Programs. ICFEM 2022 (著者と題と年は、検索の結果と、文献役の報告による。本文は開けていない)。
- DeYoung, Pfenning. Data Layout from a Type-Theoretic Perspective. MFPS 2022. arXiv:2212.06321.
- Diehl, Firsov, Stump. Generic Zero-Cost Reuse for Dependent Types. ICFP 2018.
- Dongol, Hayes, Struth. Convolution, Separation and Concurrency. arXiv:1410.4235, 2014.
- Downen, Ariola, Peyton Jones, Eisenberg. Kinds Are Calling Conventions. ICFP 2020.
- Eichholz, Campbell, Krebs, Foster, Mezini. Dependently-Typed Data Plane Programming. arXiv:2206.03457, 2022.
- Engelfriet, Inaba, Maneth. Linear-Bounded Composition of Tree-Walking Tree Transducers: Linear Size Increase and Complexity. arXiv:1904.09203, 2019. 雑誌版は Acta Informatica 58 にある。定理の番号は arXiv の第 3 版による。
- Fähndrich, DeLine. Adoption and Focus: Practical Linear Types for Imperative Programming. PLDI 2002.
- Fesefeldt, Katoen, Noll. Towards Concurrent Quantitative Separation Logic. CONCUR 2022. arXiv:2207.02822.
- Fischer, Hu, Pacheco. A Clear Picture of Lens Laws. MPC 2015 (題と年は、Nakano (2019) の文献表による。本文は開けていない)。
- Franconi, Guagliardo. The View Update Problem Revisited. arXiv:1211.3016, 2012.
- Freeman, Pfenning. Refinement Types for ML. PLDI 1991 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Fu, Kishida, Selinger. Linear Dependent Type Theory for Quantum Programming Languages. LMCS 2022.
- Fu, Xi. A Two-Level Linear Dependent Type Theory. arXiv:2309.08673, 2023.
- Fujiwara, Matsushita, Suenaga, Igarashi. Ownership Refinement Types for Pointer Arithmetic and Nested Arrays. ECOOP 2026.
- Gadouleau, Riis. Memoryless Computation: New Results, Constructions, and Extensions. arXiv:1111.6026, 2011.
- Gadouleau. Robert's Theorem and Graphs on Complete Lattices. arXiv:2309.11363, 2023.
- Gäher, Sammler, Jung, Krebbers, Dreyer. RefinedRust: A Type System for High-Assurance Verification of Rust Programs. PLDI 2024.
- Glover, Hoffmann. LFPL: Revisited and Mechanized. LICS 2026.
- Gordon, Ernst, Grossman. Rely-Guarantee References for Refinement Types over Aliased Mutable Data. PLDI 2013 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Gorse. Extended Support for Borrowing and Lifetimes in Prusti. 修士論文 (題は、Xiao (2024) の文献表による。年は、そこに書いていない。本文は開けていない)。
- Gotsman, Berdine, Cook. Precision and the Conjunction Rule in Concurrent Separation Logic. MFPS 2011.
- Grannan, Bílý, Fiala, Geer, de Medeiros, Müller, Summers. Place Capability Graphs: A General-Purpose Model of Rust’s Ownership and Borrowing Guarantees. OOPSLA 2025.
- Grodin, Chu, Li, Hoffmann, Harper. Potential Functions as Types: A Synthetic Modal Formulation of Amortized Cost. arXiv:2607.08547, 2026. 本文では 2026b と書く。
- Grodin, Li, Harper. Abstraction Functions as Types: Modular Verification of Cost and Behavior in Dependent Type Theory. POPL 2026. 本文では 2026a と書く。
- Grossman. Existential Types for Imperative Languages. ESOP 2002.
- Guan, Pit-Claudel. Precise Reasoning about Container-Internal Pointers with Logical Pinning. CPP 2026.
- Gustavsson, Sands. A Foundation for Space-Safe Transformations of Call-by-Need Programs. HOOTS 1999.
- Gustavsson, Sands. Possibilities and Limitations of Call-by-Need Space Improvement. ICFP 2001.
- Hance, Howell, Padon, Parno. Leaf: Modularity for Temporary Sharing in Separation Logic (Extended Version). arXiv:2309.04851, 2023.
- Hance, Elbeheiry, Matsushita, Dreyer. VerusBelt. PLDI 2026 (著者と題と年は、検索の結果による。本文は開けていない)。
- Haslbeck, Lammich. For a Few Dollars More: Verified Fine-Grained Algorithm Analysis Down to LLVM. ESOP 2021.
- Haziza, Holík, Meyer, Wolff. Pointer Race Freedom. VMCAI 2016.
- Ho, Boisseau, Fromherz. Borrow Calculus: a Sound Type System for Fine-grained Borrow Checking. arXiv:2612.35978, 2026.
- Ho, Fromherz, Protzenko. Sound Borrow-Checking for Rust via Symbolic Semantics. ICFP 2024.
- Ho, Protzenko. Aeneas: Rust Verification by Functional Translation. ICFP 2022.
- Ho. Formal Verification of Rust Programs by Functional Translation. 博士論文、2024.
- Hobor, Villard. The Ramifications of Sharing in Data Structures. POPL 2013 (題と年は、検索の結果による。本文は開けていない)。
- Hofmann. A Type System for Bounded Space and Functional In-Place Update. Nordic Journal of Computing, 2000.
- Hofmann. The Strength of Non-Size Increasing Computation. POPL 2002.
- Hong, Ryu. To Tag, or Not to Tag: Translating C’s Unions to Rust’s Tagged Unions. arXiv:2408.11418, 2024.
- Johnson, Rosebrugh, Wood. Lenses, Fibrations and Universal Translations. Mathematical Structures in Computer Science, 2012 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Jung, Jourdan, Krebbers, Dreyer. RustBelt: Securing the Foundations of the Rust Programming Language. POPL 2018. 本文では 2018a と書く。
- Jung. Understanding and Evolving the Rust Programming Language. 博士論文、Saarland University、2020.
- Jung, Krebbers, Jourdan, Bizjak, Birkedal, Dreyer. Iris from the Ground Up: A Modular Foundation for Higher-Order Concurrent Separation Logic. JFP 2018. 本文では 2018b と書く。
- Kim ほか. Archmage and CompCertCast: End-to-End Verification Supporting Integer-Pointer Casting. POPL 2025.
- Kissinger, Uijlen. A Categorical Semantics for Causal Structure. LMCS 2019.
- Klein, Kolanski. Separation Algebra. Archive of Formal Proofs, 2012 (著者と年は、`Separation_Algebra.thy` の先頭の行による)。
- Knoth, Wang, Polikarpova, Hoffmann. Resource-Guided Program Synthesis. PLDI 2019. arXiv:1904.07415.
- Kock. Data Types with Symmetries and Polynomial Functors over Groupoids. MFPS 2012.
- Kop, Simonsen. The Power of Non-Determinism in Higher-Order Implicit Complexity. ESOP 2017.
- Kovács. Closure-Free Functional Programming in a Two-Level Type Theory. ICFP 2024.
- Kovács. Staged Compilation with Two-Level Type Theory. ICFP 2022.
- Krishnaswami, Pradic, Benton. Integrating Linear and Dependent Types. POPL 2015 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Lammich. Generating Verified LLVM from Isabelle/HOL. ITP 2019.
- Lehmann, Geller, Vazou, Jhala. Flux: Liquid Types for Rust. PLDI 2023.
- Leitherer, Simonov, Kunjwal, Acín, Sengupta, Dourdent. Bell Scenarios Encode Classical Non-Causality. arXiv:2610.23367, 2026.
- Leroy. Formal Verification of a Realistic Compiler. CACM 2009.
- Li, Zhang. Towards a Flow- and Path-Sensitive Information Flow Analysis: Technical Report. arXiv:1706.01407, 2017.
- Li, Liu, Postol, Lampropoulos, Van Horn, Hicks. A Formal Model of Checked C (Extended Version). arXiv:2201.13394, 2022.
- Li, Aytac, Johnson-Freyd, Ahmed, Holtzen. A Nominal Approach to Probabilistic Separation Logic. LICS 2024.
- Li, Doenges, Azevedo de Amorim. Fibered Separation Logic: Weakest Preconditions, Universal Constructions, and Local Independence. arXiv:2611.08685, 2026.
- Ligatti, Blackburn, Nachtigal. On Subtyping-Relation Completeness, with an Application to Iso-Recursive Types. ACM TOPLAS, 2017 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Loader. Linear Logic, Totality and Full Completeness. LICS 1994.
- Lorenzen, Gupta, Lindley. Modes as Skew-Semirings. IMLA 2026 の草稿。
- Lorenzen, Leijen, Swierstra. FP²: Fully in-Place Functional Programming. ICFP 2023.
- Lorenzen, White, Dolan, Eisenberg, Lindley. Oxidizing OCaml with Modal Memory Management. ICFP 2024.
- Lucyshyn-Wright. Commutants for Enriched Algebraic Theories and Monads. arXiv:1604.08569, 2016.
- Machiry, Kastner, McCutchen, Eline, Headley, Hicks. C to Checked C by 3C. arXiv:2203.13445, 2022.
- Mandelbaum, Walker, Harper. An Effective Theory of Type Refinements. ICFP 2003.
- Marshall, Orchard. Functional Ownership through Fractional Uniqueness. OOPSLA 2024.
- Marshall, Vollmer, Orchard. Linearity and Uniqueness: An Entente Cordiale. ESOP 2022.
- Matheja. Automated Reasoning and Randomization in Separation Logic. 博士論文、RWTH Aachen、2020 (題と年は、Fesefeldt ほか (2022) の文献表による。本文は開けていない)。
- Matsushita, Denis, Jourdan, Dreyer. RustHornBelt: A Semantic Foundation for Functional Verification of Rust Programs with Unsafe Code. PLDI 2022.
- Matsushita, Ishii. Pure Borrow: Linear Haskell Meets Rust-Style Borrowing. PLDI 2026.
- Matsushita, Tsukada, Kobayashi. RustHorn: CHC-based Verification for Rust Programs. ESOP 2020.
- Matsushita, Tsukada, Kobayashi. RustHorn: CHC-based Verification for Rust Programs. ACM TOPLAS, 2021. ESOP 2020 の論文の雑誌版。
- Matsushita, Tsukada. Nola: Later-Free Ghost State for Verifying Termination in Iris. PLDI 2025.
- Matsushita. Non-Step-Indexed Separation Logic with Invariants and Rust-Style Borrows. 博士論文、東京大学、2023.
- Matt, Maurer, Portmann, Renner, Tackmann. Toward an Algebraic Theory of Systems. Theoretical Computer Science, 2018.
- McBride. I Got Plenty o' Nuttin'. A List of Successes That Can Change the World, LNCS 9600, 2016.
- Melliès, Stefanesco. A Game Semantics of Concurrent Separation Logic. MFPS 2017.
- Moon, Eades, Orchard. Graded Modal Dependent Type Theory. ESOP 2021. arXiv:2010.13163.
- Moran, Sands. Improvement in a Lazy Context: An Operational Theory for Call-by-Need. POPL 1999.
- Morris. The Best of Both Worlds: Linear Functional Programming without Compromise. ICFP 2016. arXiv:1612.06633.
- Murawski, Tzevelekos. Block Structure vs Scope Extrusion: Between Innocence and Omniscience. LMCS 2016.
- Nakano. Towards a Complete Picture of Lens Laws. arXiv:1910.10421, 2019.
- Nanevski, Morrisett, Birkedal. Polymorphism and Separation in Hoare Type Theory. ICFP 2006 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Ngo, Dehesa-Azuara, Fredrikson, Hoffmann. Verifying and Synthesizing Constant-Resource Implementations with Types. IEEE S&P 2017.
- O'Hearn, Yang, Reynolds. Separation and Information Hiding. POPL 2004.
- O'Connor ほか. COGENT: Certified Compilation for a Functional Systems Language. arXiv:1601.05520, 2016.
- O'Connor ほか. Cogent: Uniqueness Types and Certifying Compilation. JFP 2021.
- Ogawa, Sekiyama, Unno. Thrust: A Prophecy-Based Refinement Type System for Rust. PLDI 2025 (著者と題と年は、検索の結果と、文献役の報告による。本文は開けていない)。
- Pak, Willie, Mathur, Muehlboeck, Potanin. Partial Borrows in Rust. arXiv:2611.20576, 2026.
- Pédrot, Tabareau. The Fire Triangle: How to Mix Substitution, Dependent Elimination, and Effects. POPL 2020.
- Peters, Jacobs, Kalinichenko, Stevenson, Smith, Dreyer, Eisenberg. Mode Crossing. ICFP 2026.
- Petersen, Harper, Crary, Pfenning. A Type Theory for Memory Allocation and Data Layout. POPL 2003.
- Pottier, Protzenko. Programming with Permissions in Mezzo. ICFP 2013. arXiv:1311.7242.
- Protzenko ほか. Verified Low-Level Programming Embedded in F\*. ICFP 2017.
- Pulte, Makwana, Sewell, Memarian, Sewell, Krishnaswami. CN: Verifying Systems C Code with Separation-Logic Refinement Types. POPL 2023 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Rabern, Rabern, Macauley. Dangerous Reference Graphs and Semantic Paradoxes. Journal of Philosophical Logic, 2013.
- Racordon, Shabalin, Zheng, Abrahams, Saeta. Implementation Strategies for Mutable Value Semantics. JOT 2022.
- Raza, Gardner. Footprints in Local Reasoning. LMCS 2009. arXiv:0903.1032.
- Reynolds. Separation Logic: A Logic for Shared Mutable Data Structures. LICS 2002.
- Reynolds. Introduction to Separation Logic. カーネギーメロン大学の講義ノート (題は、x86proved の `SPred.v` のコメントによる。年は、コメントの一つが 2009 と書き、もう一つのコメントの URL は、2011 年の講義のものである。本文は開けていない)。
- Riehl, Shulman. A Type Theory for Synthetic ∞-Categories. Higher Structures 2017.
- Riley. Categories of Optics. arXiv:1809.00738, 2018.
- Rondon, Kawaguchi, Jhala. Low-Level Liquid Types. POPL 2010 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Sammler, Lepigre, Krebbers, Memarian, Dreyer, Garg. RefinedC: Automating the Foundational Verification of C Code with Refined Ownership Types. PLDI 2021.
- Schmidt-Schauß, Dallmeyer. Space Improvements and Equivalences in a Functional Core Language. WPTE 2017. arXiv:1802.06498, 2018.
- Schwerhoff, Summers. Lightweight Support for Magic Wands in an Automatic Verifier. ECOOP 2015 (題と年は、検索の結果による。本文は開けていない)。
- Shulman. Semantics of Multimodal Adjoint Type Theory. MFPS 2023.
- Simmons, Kissinger. A Complete Logic for Causal Consistency. arXiv:2403.09297, 2024.
- Simmons, Kissinger. Higher-order causal theories are models of BV-logic. arXiv:2205.11219, 2022.
- Smith, Walker, Morrisett. Alias Types. ESOP 2000 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Stam. Stable Fluids. SIGGRAPH 1999.
- Swamy, Rastogi, Fromherz, Merigoux, Ahman, Martínez. SteelCore: An Extensible Concurrent Separation Logic for Effectful Dependently Typed Programs. ICFP 2020. arXiv:2111.15149.
- Thiemann, Vasconcelos. Label-Dependent Session Types. arXiv:1911.00705, 2019.
- Toman, Siqi, Suenaga, Igarashi, Kobayashi. ConSORT: Context- and Flow-Sensitive Ownership Refinement Types for Imperative Programs. ESOP 2020. arXiv:2002.07770.
- Tsukada, Asada, Hirata. Full Definability in a Profunctorial Model. arXiv:2604.26829, 2026.
- Ullrich, de Moura. Counting Immutable Beans: Reference Counting Optimized for Purely Functional Programming. IFL 2019.
- Ullrich. Simple Verification of Rust Programs via Functional Purification. 修士論文、Karlsruhe Institute of Technology、2016.
- Vekris, Cosman, Jhala. Refinement Types for TypeScript. PLDI 2016. arXiv:1604.02480.
- Vezzosi, Mörtberg, Abel. Cubical Agda: A Dependently Typed Programming Language with Univalence and Higher Inductive Types. ICFP 2019.
- Wadler. Linear Types Can Change the World! Programming Concepts and Methods, 1990.
- Wagner, Eisbach, Ahmed. Realistic Realizability: Specifying ABIs You Can Count On. OOPSLA 2024.
- Wagner, Gierczak, Marshall, Li, Ahmed. From Linearity to Borrowing. OOPSLA 2025.
- Walker, Morrisett. Alias Types for Recursive Data Structures. TIC 2000 (読んだのは、著者らの拡張版である)。
- Weigl-Bosker, Fanchiotti, Gaudel, Lehmann, Jhala, Johnson. Raw Pointers, Refined: Agentic Verification of Unsafe Rust. arXiv:2612.20917, 2026.
- Weiss, Gierczak, Patterson, Ahmed. Oxide: The Essence of Rust. arXiv:1903.00982, 2021.
- Wilshaw, Hutton. Flow Typing: A New Lens on Linearity. POPL 2027 (発表先は、論文の本文では確かめていない)。
- Wilson. Agent Policies from Higher-Order Causal Functions. arXiv:2512.10937, 2026.
- Xi. Dependent Types in Practical Programming. 博士論文、Carnegie Mellon University、1998.
- Xi, Pfenning. Dependent Types in Practical Programming. POPL 1999.
- Xi. Imperative Programming with Dependent Types. LICS 2000 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Xi, Harper. A Dependently Typed Assembly Language. ICFP 2001.
- Xi. Applied Type System. TYPES 2003.
- Xi. Dependent ML: An Approach to Practical Programming with Dependent Types. JFP 2007 (題と年は、ほかの論文の文献表による。本文は開けていない)。
- Xi, Zhu. To Memory Safety through Proofs. arXiv:1810.12190, 2018.
- Xiao. Hyperwand: Extending the Magic Wand Operator in Separation Logic. ETH Zurich の修士課程の報告、2024 (題と年は、指導者のサイトの一覧による。報告の表紙の題は、Hyperwands である。本文は、一部を読んだ)。
- Xu. Reversible Logic Synthesis with Minimal Usage of Ancilla Bits. 修士論文、Massachusetts Institute of Technology、2015.
- Zhou, Condit, Anderson, Bagrak, Ennals, Harren, Necula, Brewer. SafeDrive: Safe and Recoverable Extensions Using Language-Based Techniques. OSDI 2006 (題と年は、ほかの論文の文献表による。本文は開けていない)。
