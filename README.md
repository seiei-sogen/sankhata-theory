# sankhata-theory

まだ誰も見つけていない数学を掘り当て、その数学の上に、次の三つを兼ねるプログラミング言語を作る。

- Lean 並みの定理証明
- Rust のような、GC なしのメモリ安全
- C 並みの速度

既存の理論を組み合わせて三つをそろえることは、目的にしない。
証明、所有、機械のコストが一つの構造から出てくる数学を探し、Lean 4 で機械化する。

いまの状態を先に書く。

- 新しい数学は、まだ見つかっていない。
- 掘る場所を四つの問いに絞った。どの問いも、文献が未解決と書いているか、読んだ範囲に答えがない。
- 四つの問いに一度に答える構造の候補を十一個出し、検証にかけた。どれも大半が既知か偽で、残ったのは狭い問いだけだった。
- 足場として、既存の理論で組んだ最小の言語を機械化した。その上で、一つ目の問いの入り口に当たる定理を Lean のカーネルで確かめた。使った技法は既知のものである。

この README は、目標、掘る問い、確かめたこと、試した候補、次にやること、進め方の順に書き、最後に足場を書く。

## 目標と、達成の条件

| | 目標 | 達成したと言える条件 |
|---|---|---|
| G1 | Lean 並みの定理証明 | プログラムの性質を Lean の命題として書ける。証明は Lean のカーネルが検査する。 |
| G2 | GC なしのメモリ安全 | 型が付いたプログラムは、解放後の使用 (use-after-free)、二重解放、メモリリークを起こさない。範囲外アクセスは、実行時の検査か Lean の証明で防ぐ。以上を、GC のない機械の上の定理として証明する。 |
| G3 | C 並みの速度 | 実行するコードに証明と型が残らない。暗黙のメモリ確保がない。更新はその場で行う。この三点は定義と定理で保証する。速度は定理にできないので、手書きの C と比べて測る。 |

## なぜ新しい数学が要るか

三つの目標には、それぞれ確立した理論がある。
証明には依存型理論、メモリ安全には所有権の型と分離論理、速度には段階化とコンパイラ検証がある。
この三つを積み上げた設計を「足場」の節に書き、最小の言語で機械化した。
積み上げても、理論どうしの継ぎ目が四つ残る。

- 純粋な意味から機械が見えない。足場では、メモリの確保と解放の純粋な意味は恒等関数である。箱に入れた値と入れていない値を、純粋な意味は区別しない。このため「暗黙の確保がない」「その場で更新する」を、純粋な意味についての定理として書けない。確保の量を型で数える方法は知られている (Hofmann 2002)。資源の量で実現関係に添字を付ける方法もある (Dal Lago & Hofmann 2005)。所有、借用、その場の更新まで同じ構造で扱うものは、読んだ範囲にない。
- 借用が規則でしか与えられていない。所有は、ヒープを交わらない断片に分けることで定義できる。可変借用は、読んだ範囲の型システムでは、規則の一覧として与えられている。所有と借用の圏論的なモデルは、文献が未解決と書いている (Marshall & Orchard 2024)。
- 型が、所有する値に依存できない。足場では、対象言語の型は実行時の値に依存しない。依存型と部分構造型を一つにした様相型理論は、文献が未解決と書いている (Shulman 2023)。
- コストが定理の外にある。足場は、速度を測って確かめる。抽象化がコストを足さないことを、機械のコストモデルに対する定理として述べた研究は、読んだ範囲にない。

継ぎ目ごとに問いを一つ立てる。
四つの問いに一つの構造が答えるなら、それが探している数学である。

## 掘る問い

問いごとに、文献の状態、最初に試すこと、捨てる条件を書く。
文献の状態は三つに分ける。

| 状態 | 意味 |
|---|---|
| 未解決と明記 | 論文が、未解決または今後の課題と書いている。その文を引用する。 |
| 見つからない | いちばん近い論文を本文まで読んだが、答えを述べたものがなかった。読めなかった文献は「言っていないこと」に挙げる。 |
| 既知 | 発表されている。このプロジェクトの成果としては主張しない。 |

### 問い 1　機械は純粋な意味を決めるか

足場の主定理は、純粋な意味から機械へ向かう。
型の付いたプログラムを機械で動かすと、結果は純粋な意味を表す。
この問いは逆を向く。

- 前半。表現を表現に写す機械の計算のうち、行儀の良いものは、ちょうど一つの純粋な関数を計算するか。
- 後半。どの純粋な関数が、確保なしに、その場で計算できるか。

前半が成り立てば、純粋な意味は人が与える定義ではなく、機械から決まるものになる。
後半に答えが出れば、G3 の条件が、純粋な意味についての定理になる。

| 状態 | 内容 |
|---|---|
| 既知 | 純粋な意味から機械への向きの健全性。Cogent が機械化している (O'Connor ほか 2016)。足場の表現関係と適合性は、これとほぼ同じ形である。 |
| 既知 | アドレスを観測しないプログラムは、メモリの付け替えについて不変である (Azevedo de Amorim ほか 2018)。アドレスの部分的な一対一対応を世界とする Kripke 関係は、名前の生成についての論理関係で使われてきた (Benton ほか 2018)。足場の言語での前半は、この二つから出る。 |
| 既知 | LFPL は、確保なしの C に翻訳できる言語で、多項式時間について完全であることが証明されている (Hofmann 2002。Glover & Hoffmann 2026 が証明を直して機械化した)。この完全性は、入出力が同じ関数を、符号化を通して定義できるという外延的なものである。 |
| 見つからない | 足跡と確保の量まで保った定義可能性。確保しない行儀の良い計算が計算する関数は、確保しない項で書けるか、という形の結果。 |

足場の言語では、前半が成り立つことを確かめた。
詳しくは「これまでに確かめたこと」に書く。
掘る場所は後半にある。

- 最初に試すこと。機械に確保の回数を数えさせ、確保しない計算が計算できる純粋な関数を、型の言葉で特徴づける。並行して、解放したアドレスを再利用する機械で、前半を述べ直す。
- 捨てる条件。後半の特徴づけが、LFPL の完全性に確保の回数を足しただけで出るなら、新しい数学はない。

### 問い 2　借用は何の普遍性か

借用の規則を、一つの普遍性から導けるか。
後方関数と予言を、その普遍性の二つの読み方として得られるか。
借りた領域を返す操作が、機械のコードを持たない射として出てくるか。

| 状態 | 内容 |
|---|---|
| 未解決と明記 | 所有と借用の圏論的なモデル。"the categorical background of uniqueness has been only briefly explored [Harrington 2006], and for more complex ownership and borrowing systems even less so. This would be a fruitful pathway for further research." (Marshall & Orchard 2024、Conclusions and Future Work) |
| 未解決と明記 | 後方関数への翻訳の正しさ。"We leave a discussion of the correctness of the Aeneas functional translation to future work." (Ho ほか 2024、1 節) |
| 未解決と明記 | 借用を扱い、メモリリークがないことまで保証する分離論理。"All known separation logics that support borrowing, including Iris, are fundamentally affine and do not guarantee leak freedom." (Matsushita & Ishii 2026、7 節) |
| 見つからない | 後方関数と予言を一つの構造から導く結果。二つが同値であることの証明。予言の表示的意味論。 |
| 既知 | 可変借用がレンズに似ること。"This bidirectional approach is akin to lenses [Bohannon et al. 2008], except we propagate the output back to possibly-many inputs" (Ho & Protzenko 2022、2 節) |
| 既知 | 可変借用の型を、optic の圏の中で、借り手を表現する対象として書けること。米田の補題による簡約である (Riley 2018、Boisseau ほか 2022)。 |

- 最初に試すこと。M2 の二級の借用を足場の言語に足し、借りた領域を返す操作が機械の命令を持たないことを、適合性の証明の中で示す。持ち主の表現を「焦点の表現」と「焦点を書き換えた後に持ち主の表現へ戻す分離含意」とに分ける補題から、借用の場合の証明が出るかを見る。
- 捨てる条件。借用の規則が、optic の圏での米田の補題による簡約に尽きるなら、定義の側に新しい数学はない。そのときは、後方関数と予言を一つの構造から導く部分だけを残す。

### 問い 3　型は、所有する値に依存できるか

所有する値や借りている値に依存する型に、意味を与えられるか。
その型理論は、無矛盾性と正規化を保つか。

| 状態 | 内容 |
|---|---|
| 未解決と明記 | 部分構造型と、依存型を持つ様相型理論との統一。"In [27], simple modal type theories were unified with substructural ones. Is there a context-lock approach to substructurality? Can it be unified with modal dependent type theory?" (Shulman 2023、7 節 (vi)) |
| 未解決と明記 | 型が線形な資源に依存することの意味。"One of the major hurdles is to understand what it means for a type to depend on a linear resource, and to provide a semantics for that kind of dependency." (Fu ほか 2022、1.3 節) |
| 見つからない | Rust 流の借用とライフタイムを持つ依存型理論で、無矛盾性、正規化、正準性のどれかを証明したもの。 |
| 既知 | 線形な依存型理論のプログラムが、GC なしのヒープ機械で、メモリを残さずに動くこと。TLL (Fu & Xi 2023) が Coq で証明している。TLL に借用はない。 |

- 最初に試すこと。足場の表現関係を、型が純粋な値に依存する場合へ広げる。長さを値として持つ配列が最初の例になる。
- 捨てる条件。TLL の方法、つまり依存を証明の層に限り実行時には消す方法で、問い 1 と問い 2 の答えがそのまま依存型に持ち上がるなら、この問いは独立した問いではない。

### 問い 4　コストは同じ構造に入るか

抽象化がコストを足さないことを、機械のコストモデルに対する定理として述べられるか。
値が所有するヒープの断片と、計算のコストを、一つの代数で数えられるか。
速度そのものは定理にできない。
定理にしたいのは、抽象化を使ったプログラムと、それを手で展開したプログラムが、同じコストで動くことである。

| 状態 | 内容 |
|---|---|
| 未解決と明記 | 非可換なコストモデル。"We leave the incorporation of such cost models to future work." (Grodin ほか 2026b、7 節。such cost models は、直前の文の non-commutative cost model を指す) |
| 見つからない | ゼロコスト抽象を、機械のコストモデルに対する定理として述べたもの。 |
| 見つからない | 実現子が所有するヒープの断片とコストを、C 水準の機械の上で、一つの部分モノイドとして数える実現可能性。 |
| 既知 | 消去すると恒等関数になることを「ゼロコスト」と呼ぶ定式化 (Diehl ほか 2018)。 |
| 既知 | 述語に、コストのモノイドと資源の代数の積で次数を付ける分離論理 (Li ほか 2026)。実装のコストが仕様のコストを超えないことを、型の貼り合わせで示す枠組み (Grodin ほか 2026a)。 |

- 最初に試すこと。足場の機械に、確保の回数を数えるコストを付ける。確保しない項の実行がコスト 0 であることを、型から証明する。
- 捨てる条件。Li ほか (2026) の次数付けを足場の表現関係に載せるだけで足りるなら、新しい数学はない。そのときは既存の理論として使う。

## これまでに確かめたこと

問い 1 の前半を、足場の最小の言語 (M1) の上で確かめた。
どの定理も `sorry` を含まず、Lean のカーネルが検査している。

| 定理 | 述べていること |
|---|---|
| `HasType.denote_coherent` | 同じ型付けの判定の二つの導出は、同じ純粋な意味を与える。 |
| `R_precise`、`R_functional` | 同じ機械の値が同じヒープの中で表す純粋な値と、そのために使う断片は、あっても一つである。 |
| `addrOf_not_pure`、`freshAddr_not_pure`、`anyLive_not_pure` | 足場の三つ組の仕様を満たしても、純粋な関数を計算しない機械の計算がある。 |
| `AddrInvariant.descent` | 表現を表現に写す機械の計算が、アドレスの部分的な付け替えについて不変なら、それはちょうど一つの純粋な関数を計算する。 |
| `run_invariant`、`HasType.denote_unique` | 変数が一つの項の実行は、この不変性を満たす。型の付いた項の実行が計算する純粋な関数は、その項の純粋な意味だけである。 |
| `not_descent_globalAddrInvariant` | メモリ全体の同型についての不変性では、上の定理の仮定として足りない。 |

三つ組の仕様は、機械の計算がメモリエラーなしに停止し、所有しない断片を書き換えず、結果が何らかの純粋な値を表すことを言う。
これだけでは、結果が入力の純粋な値で決まるとは限らない。
反例は三種類ある。
引数のアドレスを整数として返す計算 (`addrOf`)、次に確保されるアドレスを返す計算 (`freshAddr`)、所有しない断片に領域があるかを読む計算 (`anyLive`) である。
三つとも Lean で直接書いた機械の計算で、対象言語の項ではない。
`addrOf` と同じように動く項はない (`not_run_addrOf`)。

`AddrInvariant` は、二つのメモリの間の、アドレスの部分的な一対一対応についての条件である。
対応する入力から始めた二つの実行は、対応を広げたうえで、対応する結果に着く。
メモリ全体を一斉に付け替える不変性 (`GlobalAddrInvariant`) とは別の条件で、どちらも他方を含まない。

確かめた範囲は狭い。

- 引数が一つの計算だけを扱う。
- M1 には、ループ、借用、アドレスの再利用がない。M1 の機械は解放したアドレスを再利用しないので、対応は広がるだけで済む。
- 不変性は十分条件である。必要条件かどうかは調べていない。
- `AddrInvariant.descent` は、純粋な関数を `Classical.choice` で取り出す。

形式的な結果を信じる前に、`SankhataTheory/Invariance.lean` の `AddrInvariant` と `SankhataTheory/Triple.lean` の `Triple` の定義が、ここに書いた意味に合っているかを確かめてほしい。

## 試した候補

四つの問いに一度に答える構造の候補を、四つの角度から十一個出した。
型理論、圏論、隣の分野、機械の側から、それぞれ別の提案役が出した。
一つは提案役が自分で反駁したので、「潰れた予想」に書いた。
残る十個を、提案役とは別の検証役が、いちばん近い論文を本文まで読んで照らし、反例を探した。

十個とも、大半が既知だった。
新しい数学の候補は、いまのところ表の右の列にしかない。

| 候補 | 考え | 既知だったこと | 残った問い |
|---|---|---|---|
| ヒープの種 | 型の配置を、アドレスの集合の上の組合せ論的な種とみる。純粋な意味は、付け替えで割った商になる。 | M1 の配置はどれも自由な種で、コンテナと同じである (Kock 2012)。分離積を Day 畳み込みとみるのも既知である (Li ほか 2024)。種の言葉が足すものは、M1 では残らない。 | アドレスを再利用する機械で、問い 1 の前半が成り立つか。種の問いではなく、名前と Kripke 関係の問いである。 |
| 表現される借用 | 可変借用を、optic の圏で、借り手を表現する対象として定義する。 | 定義は米田の補題による簡約で、Riley (2018) と Boisseau ほか (2022) にある。 | 返す操作が命令を持たない二級の借用の適合性。問い 2 の最初の実験にした。 |
| 時空の分離 | ヒープの履歴の上の述語に、空間の分離積と時間の連結を置き、交換律で結ぶ。借用は、所有の時間の前半とみる。 | 二つの積と交換律のモデルは Dongol ほか (2014) にある。借用を履歴とみるのは Pure Borrow (Matsushita & Ishii 2026) である。 | 停止する一階の言語で、RustBelt の借用の規則を later 様相なしに、機械に対して健全に示せるか。Gillian-Rust (Ayoun ほか 2025) は later を外した規則を使い、その正当化を見込みにとどめている。 |
| ライフタイムの相 | ライフタイムの終わりを相の命題とし、借用を、終わる前と後への分解とみる。 | 終わりの印の束と、貸し手を「終わったら戻る」とする構成は、RustBelt と Nola (Matsushita & Tsukada 2025) にある。 | Nola と RustBelt の構成が、開いた部分と閉じた部分への分解の、分離論理での普遍的な形か。偽かもしれない。 |
| トープとしてのライフタイム | ライフタイムを単体型理論の形の層とし、可変借用を延長型とみる (Riehl & Shulman 2017)。 | 状態を自明な圏にとると、延長型は更新の履歴になる。これは Pure Borrow にある。 | その場で元に戻せない更新を持つ言語で、向きのある区間が要るか。M1 のその場の更新はどれも元に戻せるので、M1 と M2 では向きを使わない。 |
| 所有を渡すゲーム | 手番がメモリ領域の所有を渡すゲーム意味論。 | 所有を運ぶ手番 (Melliès & Stefanesco 2017)、手番に載る私的な記憶 (Murawski & Tzevelekos 2016) がある。 | 所有した領域を返さずに渡せるとき、新しい戦略のクラスが出るか。 |
| 記憶の可換子 | 機械の操作のモノイドから、二重可換子として領域を、可換性としてフレームを導く。 | 可換子と二重可換子の一般論は Lucyshyn-Wright (2016) にある。領域はモノイドだけでは決まらない。モノイドの自己同型が領域を動かす。 | 型の付いた観測者が、表現関係の像をちょうど切り出すか。M1 では成り立つと見込む。成り立っても、問い 1 の前半の言い換えにとどまる。 |
| エクステントの計算 | アドレスを 0 セル、型の付いた連続領域を 1 セル、その場のプログラムを 2 セルとする。 | 端点を持たせると、隣接の積は分離積に帰着する。分割と結合に実行時のコストがないことは、ATS の配列のビュー (Xi) と配列の分離論理 (Brotherston ほか 2017) にある。 | なし。平らなメモリの機械を作るときに、既知の道具として使う。 |
| 格納の幾何 | 純粋なプログラムを場所のない因果構造とし、実行をアドレスと時間への埋め込みとみる。 | 結果が割り当て器によらないのは、安全な言語で確保が観測できないことである (Azevedo de Amorim ほか 2018)。最小のセル数は区間グラフの彩色で決まる。解放の直後の確保によるその場の更新は、Lean 4 の reset と reuse である (Ullrich & de Moura 2019)。 | なし。適合性を割り当て器について一般にする実験は、足場に役立つ。 |
| 分離するパラメトリシティ | 表現関係を、内部パラメトリシティを持つ線形な依存型理論のブリッジ型とし、適合性を内部の抽象化定理とみる。 | 外部の形は Birkedal & Yang (2008) にあり、抽象化定理は健全性の系になる。 | 線形な型と、資源を捨てられない BI に値を取るブリッジを持つ型理論のモデル。M1 についての新しい定理は出ない。 |

## 潰れた予想

候補の中の予想のうち、反例で偽と分かったものを残す。
同じ場所を二度掘らないためである。
反例は、使い捨ての Lean のファイルか、小さなプログラムで確かめた。
このリポジトリには入れていない。

- プログラムごとに、確保と解放の数が決まる。和の型の値で分岐し、片方の枝でだけ確保する項があるので、偽である。
- 資源 `P` を、借り手の側 `P ∨ †α` と貸し手の側 `†α −∗ P` に分けられる。`†α` はライフタイム `α` が終わったことを表す。この分け方は、一つのセルのヒープのモデルで成り立たない。成り立たせるには、終わりの時点で所有を移す仕組みが要る。RustBelt と Nola はその仕組みを作っている。
- フレームの書き換えと可換な操作は、コストもフレームによらない。フレームの中身で分岐してから書き戻す操作は、可換なのに手数が変わる。可換性は入出力で決まり、コストは手順で決まる。
- 領域の束の中心は、生きているアドレスの冪集合である。どの変換も操作として使える、1 ビットのセル二つの機械で、中心は最小と最大の二つだけになる。
- RustHorn の「今の値と最後の値」の対は、ライフタイムの上の延長型と一致する。一致するのは一歩のライフタイムだけで、二歩以上では最後の点への制限は同値にならない。
- 字句的な借用は、問いと答えで括弧付けされた戦略になる。可変参照を返す関数では、呼び出しが答えた後も貸し出しが続く。
- 型と純粋な意味が借用の形をしていれば、機械ではその場で動く。`free` してから `alloc` する項は、型も純粋な意味も変数一つの項と同じなのに、機械では確保し直して別のアドレスに着く。
- 静的なメモリ管理を妨げるものが、コホモロジーの障害類として現れる。構造化された制御では、合流点で残った解放を各枝に押し込めるので、障害類はいつも消える。M1 と M2 では中身がない。提案役が自分で反駁した。

## 次にやること

上から順に進める。
一つずつ issue にしてある。

1. 問い 1 の後半を試す。機械に確保の回数を数えさせ、確保しない計算が計算できる純粋な関数を、型の言葉で特徴づける ([#2](https://github.com/seiei-sogen/sankhata-theory/issues/2))。
2. 解放したアドレスを再利用する機械で、降下の定理を述べ直す ([#3](https://github.com/seiei-sogen/sankhata-theory/issues/3))。
3. 問い 2 の最初の実験として、返す操作が命令を持たない二級の借用を足場の言語に足す ([#4](https://github.com/seiei-sogen/sankhata-theory/issues/4))。
4. この README を、書き手とは別のエージェントにレビューさせる ([#5](https://github.com/seiei-sogen/sankhata-theory/issues/5))。
5. 「言っていないこと」に挙げた、読めていない文献を確かめる ([#6](https://github.com/seiei-sogen/sankhata-theory/issues/6))。

## 進め方

一つの問いを、次の順で進める。

1. いちばん近い論文を本文まで読み、未解決と書いてある文を抜き出す。
2. 予想を、Lean の命題として書ける大きさまで小さくする。
3. 予想を立てた者とは別の検証役が、先行研究との重なりと反例を探す。
4. 残った予想を Lean で証明する。反例が見つかれば、反例を Lean で示す。
5. 証明は「これまでに確かめたこと」に、反例は「潰れた予想」に、既知と分かったものは「試した候補」に書く。

最初の一歩は、Lean のカーネルが検査できる大きさの定理か反例にする。
検証の段取りは ETRIEL の構成図を、結果の書き方は [quadratic-mc-gap](https://github.com/ObuchiYuki/quadratic-mc-gap) の README を参考にした。

## 言っていないこと

- 新しい数学を見つけた、とは言っていない。
- 「これまでに確かめたこと」の定理が新しい、とは言っていない。降下の定理は、アドレスの部分的な一対一対応を世界とする Kripke 関係から出る、表現の独立性の系である。
- 「試した候補」の右の列は結果ではない。検証役が先行研究と照らした後に残った、掘る方向である。
- 「見つからない」は、読んだ範囲に見つからなかったという意味である。次の文献は読めていない。Wagner ほかの Realistic Realizability (OOPSLA 2024) と From Linearity to Borrowing (OOPSLA 2025)、Wilshaw と Hutton の Flow Typing: A New Lens on Linearity、RustHornBelt、Petersen ほかの A Type Theory for Memory Allocation and Data Layout (POPL 2003)、OxCaml のモードとレイアウトの論文、arXiv にない 1990 年代から 2000 年代の文献である。
- 文献についての記述を、Lean は検査していない。文献調査、予想の提案、検証、Lean の証明の探索には AI を使った。引用は、論文の本文から機械的に抜き出した文である。

## 足場

ここから先は、掘るための足場である。
既存の理論を組み合わせた設計で、M1 まで機械化してある。
問いに答えが出るたびに、足場はその数学の上に作り直す。

### 三つの層に分ける

```text
論理層  Lean そのもの。仕様、証明、コンパイル時の計算を受け持つ。
  ▲
  │  純粋な意味 ⟦e⟧   プログラム e を Lean の純粋な関数として読む。
  │
資源層  対象言語。所有権と借用の型が付いた、一階の小さな言語。
  │
  │  実行   プログラム e を、ヒープを書き換える命令として動かす。
  ▼
機械層  ヒープのある抽象機械。確保、解放、その場での更新を行う。C 風の中間言語に変換する。
```

対象言語のプログラムには、意味を二通りに与える。
一つは Lean の純粋な関数である。
これを純粋な意味と呼び、`⟦e⟧` と書く。
もう一つは、ヒープを書き換える抽象機械の上での実行である。
以下、この抽象機械を機械と呼ぶ。
所有権の型は、実行の結果が純粋な意味と一致することを保証する。
性質は `⟦e⟧` について Lean で証明し、動かすときは機械で実行する。

層をこう分ける理由は二つある。

- 副作用を論理に入れないためである。依存型と副作用は、そのままでは両立しない (Pédrot & Tabareau 2020)。値を一意に所有していれば、その値への破壊的な更新を、ほかのコードは観測できない。そこで更新を、純粋な関数の実装として扱う。
- 抽象化のコストをコンパイル時に消すためである。多相、高階関数、型の計算は Lean の側に書き、Lean が対象言語のコードを生成する。二段階型理論による段階化 (Kovács 2022, 2024) と同じ考え方である。対象言語に残るのは単相で一階のコードなので、そのまま C に変換できる。

### 型に、純粋な値と機械上の表現を対応させる

対象言語の型 `τ` ごとに、次の二つを定義する。

- `⟦τ⟧` は Lean の型である。純粋な値の集まりを表す。
- `R τ v w h` は Lean の命題である。機械の値 `w` が、ヒープの断片 `h` を所有して、純粋な値 `v : ⟦τ⟧` を表すことを言う。`R` を表現関係と呼ぶ。

例として、ヒープ上の領域を一意に所有する型 `own τ` を見る。
`⟦own τ⟧ = ⟦τ⟧` と定義するので、純粋な意味にポインタは現れない。
`R (own τ) v w h` が成り立つのは、`w` がアドレスで、`h` が「`w` の指す領域」と「その中身が `v` を表すのに使う断片」とに分かれるときである。

対の表現関係は、ヒープを交わらない二つの断片に分け、各成分に一つずつ渡す。
エイリアスがないことは、この「交わらない」で表す。
分離論理の分離積と同じものである。

### 主定理は適合性である

```text
Γ ⊢ e : τ       e に資源層の型が付く。
R Γ γ ρ h       環境 ρ が、ヒープ h を所有して、純粋な値の組 γ を表す。
⟦e⟧ γ = v       e の純粋な意味は、γ のもとで v である。
────────────────────────────────────────────────────────────
h と交わらないどんなヒープ f に対しても、
機械は (e, ρ, h ⊎ f) から始めて、メモリエラーを起こさずに停止する。
停止したときの状態 (w, h′ ⊎ f) は R τ v w h′ を満たす。
```

この定理を適合性と呼ぶ。
適合性から次のことが言える。

- 機械はメモリエラーを起こさない。解放後の使用、二重解放、範囲外アクセスは、機械の定義でメモリエラーにしておく。機械に GC はない。G2 はここから出る。
- 停止したときに残るヒープは、結果が所有する `h′` と、機械が触れなかった `f` だけである。メモリリークはない。
- `w` は `v` を表す。`⟦e⟧` について Lean で証明した性質は、実行結果にも成り立つ。G1 の証明が G3 のコードに届くのは、このためである。

上の形は M1 のものである。
借用を足すマイルストーンでは、借りた領域を持ち主に返すことを結論に加える。

`⟦e⟧` は部分関数にする。
範囲外の添字のように、検査を省いた演算の前提が破れると、`⟦e⟧` は未定義になる。
未定義にならないことは、Lean で証明する。
検査付きの演算だけを使うプログラムは、型が付けば未定義にならない。
Rust の安全な部分に当たるのは、この範囲である。

### 三つの案から A を選ぶ

| 案 | 内容 | 利点 | 難点 |
|---|---|---|---|
| A | Lean を論理層に使い、対象言語を Lean の中に定義する。上に書いた方針である。 | G1 は Lean がそのまま満たす。機械化する対象は一階の言語で済む。 | 独立した言語にならない。対象言語の型は実行時の値に依存できない。 |
| B | 資源を数える依存型理論を新しく作る。量的型理論に一意性と借用を足す。 | 一つの言語になる。実行時の値に依存する型を書けて、実行時には消せる。 | 無矛盾性と正規化を証明し直す。依存型とライフタイム付きの借用を合わせた理論は、確立したものがない。 |
| C | Rust を対象言語にし、Aeneas で Lean に写す。 | 今日から使える。コンパイラもライブラリもある。 | 言語は二つのままである。翻訳の正しさは証明されていない。unsafe を扱えない。証明で境界検査を消せない。 |

A で始める。
B は論理層を作り直す。
次数付きの依存型理論の機械化は、借用も低水準の実行モデルも含まない範囲で、それだけで一つの研究成果である (Abel ほか 2023)。
A はその部分を Lean に任せ、資源層と、それを論理層と機械層に結び付ける定理に労力を集める。

A の成果は、あとで B に進んでも使える。
B の型理論の健全性は、型に「純粋な値」と「ヒープ上の表現」を割り当てるモデルで示すことになる。
A の三層は、そのモデルの一階の部分に当たる。

近い先行物は五つある。

- ATS (Xi 2003) は、依存型と線形型を持ち、GC なしで C 並みに動く。証明に使える論理は Lean より狭く、一般の数学は書けない。
- Low\* (Protzenko ほか 2017) は、F\* に埋め込んだ低水準言語で、C を出力する。三つの目標に最も近い。所有権の型はなく、メモリ安全をプログラムごとに証明する点が違う。
- Cogent (O'Connor ほか 2021) は、一意性型を使い、純粋な意味と生成した C の一致を Isabelle で証明する。借用は読み取り専用の一時的なものに限る。
- Aeneas (Ho & Protzenko 2022) は、安全な Rust を Lean の純粋な関数に写す。C 案の難点がそのまま当てはまる。
- TLL (Fu & Xi 2023) は、線形な依存型理論で、C を出力する。プログラムが GC なしで、メモリを残さずに動くことを Coq で証明している。借用はない。

足場の計画は、Cogent が証明した「純粋な意味と実行の一致」を、Rust 並みの借用と Lean の証明に広げる。
これは既存の理論の組み合わせである。
新しい数学は「掘る問い」の側で探す。

## 足場に使う理論

| 理論 | この計画での役割 | 出典 |
|---|---|---|
| 依存型理論 | 論理層になる。Lean のものをそのまま使う。 | Lean 4 |
| 二段階型理論 | Lean をコンパイル時に、対象言語を実行時に割り当てる。 | Kovács 2022, 2024 |
| 線形型、一意性型、借用 | エイリアスを型で禁じる。その場での更新と、コンパイル時に決まる解放を正当化する。 | Wadler 1990、Marshall ほか 2022、Wagner ほか 2025 |
| 分離論理 | ヒープを交わらない断片に分けて、所有を述べる。表現関係 `R` と unsafe 層の証明に使う。 | Reynolds 2002 |
| 実現可能性と論理関係 | 型の意味を「純粋な値」と「それを実現する機械の状態」の組で与える。適合性は、この論理関係の基本補題である。 | Atkey 2018、Jung ほか 2018a、Matsushita ほか 2022 |
| コンパイラ検証 | 機械から C 風の中間言語への変換が意味を保つことを、シミュレーションで示す。 | Leroy 2009、O'Connor ほか 2021 |
| 量的型理論 | 変数を使わない (0)、一度だけ使う (1)、何度でも使う (ω) を一つの半環で数える。B 案に進むときの出発点になる。 | McBride 2016、Atkey 2018 |
| 圏論的意味論 | 三層の関係を関手として書き、どの構造を保つべきかを決める。 | 下の三点 |

線形性と一意性は別の性質である (Marshall ほか 2022)。
線形性は「この先一度だけ使う」という約束で、一意性は「ほかに参照がない」という保証である。
その場での更新に要るのは一意性である。
対象言語では、所有する値は作ったときから一意で、型はそれを線形に扱う。
このため二つは一致する。

圏論から使う対応は三つある。

- 純粋な意味 `⟦·⟧` は忘却関手になる。資源層の射は、機械のコードで実現できる純粋な関数とみなせる。`⟦·⟧` は「実現できる」という条件を忘れる。量的型理論のモデル (Atkey 2018) にある忘却関手と同じ形である。
- 分離積は、ヒープの合併に沿った Day 畳み込みである (O'Hearn & Pym 1999)。
- 可変借用はレンズに似ている (Ho & Protzenko 2022)。借用のし直しはレンズの合成に当たる。レンズの表現定理は米田の補題から出る (Boisseau & Gibbons 2018)。この対応を借用の定義にまで強められるかは、問い 2 で扱う。

## 足場のマイルストーン

どのマイルストーンも、次の三つを満たしたときに完了とする。

- `lake build` が通る。
- そのマイルストーンの定理に `sorry` がない。
- 定理に `#print axioms` をかけると、`propext`、`Classical.choice`、`Quot.sound` のほかに公理が出ない。

| | 足すもの | 証明すること、測ること |
|---|---|---|
| M0 準備 | Lake プロジェクトと CI。`SankhataTheory.lean` をルートのモジュールにする。 | CI で `lake build` が通る。`sorry` があると CI が失敗する。 |
| M1 線形のコア | 機械整数、積、和、`own`。借用とループはない。型付け、純粋な意味、機械、表現関係を定義する。 | 適合性。 |
| M2 借用と配列 | 二級の借用、固定長配列、検査を省いた添字、再帰的なデータ型と構造的再帰、回数が先に決まる範囲ループ。 | 適合性。検査付きの演算だけを使うプログラムが未定義にならないこと。配列をその場で反転する関数の純粋な意味が `List.reverse` に一致すること。 |
| M3 C への変換 | C 風の中間言語とその意味論、コンパイラ、C の出力、Lean のマクロによる表層構文、型検査器、`f64`。 | 機械から中間言語へのシミュレーション。中間言語の `malloc` が `own` の値を作る式からしか生じないこと。型検査器が通したプログラムに型が付くこと。ステンシル計算の実行時間が手書きの C の 1.1 倍以内であること。 |
| M4 一級の借用 | ライフタイム付きの参照。関数から返せて、データ構造に入れられる。長さを実行時に持つスライス。 | 適合性。Rust の `get_mut`、`split_at_mut`、可変イテレータに当たる例。 |
| M5 unsafe 層 | 生ポインタ、未初期化メモリ、機械の上の分離論理。 | 生ポインタで書いた可変長配列が、`List` をモデルとする安全な型を持つこと。 |
| M6 決定的な並列 | 所有が交わらない二つの計算を並列に動かす fork-join。 | データ競合がないこと。どの実行順でも結果が純粋な意味に一致すること。 |

M1 は、最小の言語で三層すべてを定義し、適合性まで証明する。
方針が成り立つかどうかは、ここで分かる。
M3 を終えると、小さな言語の上で三つの目標がそろう。
M4、M5、M6 は互いに依存しないので、順番を入れ替えられる。
M4 以降も、足した機能を中間言語、コンパイラ、シミュレーションの証明、C の出力まで通す。

問いは、マイルストーンの上で試す。

- 問い 1 は M1 で始めた。アドレスの再利用は M1 の機械を取り替えて試し、配列は M2 で試す。
- 問い 2 は M2 の二級の借用で始め、M4 で一級の借用に進む。
- 問い 3 は B 案に当たる。問い 1 と問い 2 の答えが、その意味論の材料になる。
- 問い 4 は M3 で試す。M3 は実行時間を測る。問い 4 は、測る前に言えることを定理にする。

各マイルストーンの補足を書く。

- M2 の二級の借用は、値として保存も返却もできない借用である。関数の引数と、字句的なスコープの中だけで使う。純粋な意味では、`&mut τ` を受け取る関数は「`τ` を受け取り、更新後の `τ` を返す関数」になる。Wadler (1990) の `let!`、Cogent、可変値意味論 (Racordon ほか 2022) がこの範囲にある。
- M2 の固定長配列は、長さを型に書く。長さは Lean の自然数で、実行時には変わらない。範囲ループの純粋な意味は畳み込みである。
- M2 の検査を省いた添字は、証明で境界検査をなくすための演算である。添字が範囲内であることを Lean で証明すると、実行時の検査なしでアクセスできる。
- M3 のステンシル計算は、例えば Stable Fluids (Stam 1999) の拡散ステップにする。配列のその場での更新、境界検査の除去、内側のループにメモリ確保がないことを、一つの例で測れる。`f64` は不透明な値として扱い、その値についての証明は求めない。
- M4 では、純粋な意味の与え方に候補が二つある。後方関数 (Ho & Protzenko 2022、Ho ほか 2024) と予言 (Matsushita ほか 2020) である。型システムの候補には Oxide (Weiss ほか 2019)、Wagner ほか (2025)、Pure Borrow (Matsushita & Ishii 2026) がある。表の三つの例を小さく試作してから選ぶ。
- M4 の `split_at_mut` と可変イテレータは、Rust でも unsafe で実装されている。M4 ではプリミティブとして足し、表現関係に対する健全性を適合性の証明の中で示す。
- M5 では、unsafe な実装に、安全な型、純粋なモデル、実装がモデルを実現することの証明の三つを付ける。Rust では検査の外にある unsafe が、ここでは証明義務になる。この考え方は RustBelt (Jung ほか 2018a) と RustHornBelt (Matsushita ほか 2022) から借りる。証明の道具は借りず、M1 で作るヒープ述語を使う。二つの研究が使う Iris (Jung ほか 2018b) の論理は、停止を保証せず、資源を捨てることを許す。そのままでは、適合性の「停止する」と「メモリリークはない」を示せない。
- M6 の機械は、二つの計算の命令を任意の順に混ぜて実行する。出力する C はスレッドのライブラリを呼ぶ。このライブラリは、信頼するものに加わる。

## 現在の状態

M0 と M1 を終えた。
Lean のコードは `SankhataTheory/` にある。

| モジュール | 内容 |
|---|---|
| `Syntax` | 対象言語の型と項 |
| `Typing` | 型付け |
| `Pure` | 純粋な意味 |
| `Heap` | ヒープの断片 |
| `HProp` | ヒープ述語と分離積 |
| `Machine` | 機械 |
| `Triple` | 機械の計算の仕様 |
| `Rep` | 表現関係 |
| `Adequacy` | 適合性 |
| `Coherence` | 同じ判定の二つの導出が、同じ純粋な意味を与えること |
| `Invariance` | アドレスの部分的な付け替えについての不変性 |
| `Descent` | 不変な機械の計算が、ただ一つの純粋な関数を計算すること。三つ組の仕様だけでは足りないことを示す反例 |
| `Examples` | 例 |

適合性は定理 `SankhataTheory.adequacy` である。
この定理が使う公理は `propext` と `Quot.sound` だけである。

M1 で次のことを決めた。

- 項は、変数を de Bruijn 添字で表し、型の注釈を持たない。機械はこの項をそのまま実行する。
- 型付けは、項とは別の判定にする。文脈は、変数の型の並び `Δ` と、項が所有する変数を示す `u` とに分ける。部分項には、`u` を分けて渡す。
- 純粋な意味は、型付けの導出についての再帰で定義する。
- 機械は、項についての構造的再帰で書いたインタプリタにする。M1 にはループも再帰もないので、機械は必ず停止する。
- 機械整数は `BitVec 64` にする。演算は、2^64 を法とする加算、減算、乗算である。
- `own` の演算は、確保、解放、その場での書き換えの三つにする。書き換えは古い中身を返す。
- 機械は、解放したアドレスを再利用しない。解放後の使用と二重解放は、領域のないアドレスへの操作になり、メモリエラーで止まる。
- 適合性は、分離論理の三つ組で証明する。三つ組は、機械の計算がメモリエラーを起こさずに停止すること、所有しない断片に触れないこと、残る断片が事後条件のとおりであることを言う。

Lean の適合性は、「主定理は適合性である」の節の形と二点で違う。

- 機械の状態が、ヒープと、次に確保するアドレスの組になっている。定理は、そのアドレス以上の領域が使われていないことを仮定する。空のヒープから始めた実行は、この仮定を満たす。
- `⟦e⟧` は、項 `e` の意味ではなく、型付けの導出の意味である。同じ判定の導出は、どれも同じ意味を与える (`HasType.denote_coherent`)。

M1 には次のことが残っている。

- 型検査器がない。型付けの導出は手で書く。
- 機械が解放後の使用と二重解放を必ずメモリエラーにすることは、証明していない。二つの例で確かめただけである。
- 機械が全域関数なので、適合性の「停止する」は定義から出る。証明する中身ができるのは、繰り返しを足す M2 である。

## やらないこと

- 独立した処理系は作らない。構文解析器もパッケージ管理も対象外である。対象言語は Lean の中の言語として作る。
- Rust の全機能は目指さない。トレイト、クロージャ、async、パニックの巻き戻しは入れない。多相と高階関数は Lean の側に書く。
- 共有メモリの並行性は扱わない。ロック、アトミック、参照カウントは M6 より後にする。
- C コンパイラは検証しない。出力した C は既存のコンパイラに渡す。
- 論理層は、問い 3 に答えが出るまで作り直さない。

## リスクと代替策

| リスク | 代替策 |
|---|---|
| 新しい数学が見つからない。問いが既知の理論で解けるか、答えが否定になる。 | 結果を「潰れた案」に書き、問いを立て直す。足場のマイルストーンは問いと独立に進むので、小さな言語の上で三つの目標をそろえる作業は止まらない。 |
| M4 は研究課題である。純粋な意味と両立する一級の借用を、小さなコアで機械化できるとは限らない。 | 二級の借用にとどめる。Cogent は、これより狭い借用だけでファイルシステムを実装している。 |
| ヒープの分割についての推論を手で書くと、証明が長くなる。 | M1 を小さく保ち、そこでヒープ述語用のタクティクを作ってから言語を広げる。 |
| 構造を整えても、C 並みの速度が出るとは限らない。 | M3 で測る。届かなければ、中間言語と、出力する C の形を直す。 |
| 自前で定義する中間言語の意味論が、実際の C と食い違う。 | 出力する C を狭い部分集合に限り、未定義動作になりうる書き方を使わない。 |
| 型が実行時の値に依存できないことが、書きたいプログラムの妨げになる。 | B 案を検討する。A の三層を、そのモデルの一階の部分として使う。 |

証明が保証するのは、中間言語の意味論までである。
この計画は、次の五つを信頼する。

- Lean のカーネル
- 中間言語の意味論が実際の C に合っていること
- C を出力するプログラム
- C コンパイラ
- メモリとスタックが尽きないこと

機械と中間言語は、メモリを無限として定義する。
出力する C は、確保に失敗すると異常終了する。

## 仮に決めたこと

次の点は、計画を書くために仮に決めた。
異論があれば変える。

- A 案で始める。
- 対象言語のコアは線形にする。ヒープを所有する値は、暗黙に捨てることも複製することもできない。破棄は表層構文が挿入する。こうすると、メモリリークがないことまで証明できる。機械整数のようにヒープを持たない値は、自由に複製でき、捨てられる。
- 対象言語のプログラムは必ず停止する。繰り返しは、構造的再帰と範囲ループに限る。`while` と一般の再帰は入れない。
- 検査付きの演算は、失敗を和の型の値で返す。異常終了はしない。
- 未定義動作は「純粋な意味が未定義になる」で表し、Lean の証明で排除する。Low\* や Aeneas と同じやり方である。
- 出力先は C にする。LLVM IR にはしない。
- 性能の合格線は、手書きの C の 1.1 倍にする。
- Mathlib には、必要になるまで依存しない。

## 文献メモ

問いに使えるかを確かめるために読んだ論文と、その判断を書く。
「試した候補」は構造の候補を扱う。ここは論文を扱う。

### Petrowitsch 2026　ホモトピー型理論は初等 ∞-トポスの内部言語である

arXiv:2612.10708v1。2026 年 12 月 7 日投稿、52 ページ、査読前である。
2026 年 12 月 9 日に読んだ。

判断を先に書く。

- 四つの問いには、直接は使えない。
- 問い 3 で B 案に進むときに、定理の形と枠組みが手本になる。そのときに読み直す。

論文が証明していることは次のとおりである。

- Kapulkin と Lumsdaine (2018) の内部言語予想の最上段を証明する。"We prove the internal language conjecture for homotopy type theory and elementary ∞-toposes as formulated by Kapulkin and Lumsdaine." (要旨)
- 型理論の側は、Σ 型、Π 型、内包的な同一性型、関数外延性と、一価な宇宙の累積的な階層を持つ型理論のモデルの圏である。意味論の側は、宇宙の階層を持つ初等 ∞-トポスの ∞-圏である。前者を型理論的同値で局所化すると、後者と同値になる (定理 5.30)。
- 到達不能基数が十分にあることを仮定する (仮定 5.17)。
- 道具は Nguyen と Uemura (2025) の ∞-型理論である。型理論を、表現可能な射を持つ ∞-圏として定義する。この論文は、そこに一価な宇宙を足す。
- 副産物として、Π 型と局所デカルト閉 ∞-圏についての Nguyen と Uemura の定理に、完全な証明を与える (定理 5.33、注意 5.34)。

論文が扱っていないことは次のとおりである。

- 高次帰納型は入っていない。"The step that requires new ideas is the coherence theorem, since having higher inductive types is not a closure property of a universe" (注意 5.36)
- 宇宙を持つことをモデルの性質とし、射が宇宙を保たなくてよい場合には届かない。"Such a category of models does not obviously arise as the category of theories over a type theory in the sense of Section 4, so the methods used here do not apply to it directly." (注意 5.32)。この場合は Maruyama (2026) が独立に扱っている、と論文は書いている。
- 線形型、部分構造型、様相、資源、機械、コストは出てこない。本文を substructural、modal、resource、ownership、affine で検索して、出現はなかった。linear の出現は "linearly ordered set" の一箇所だけである。

直接は使えない理由は三つある。

- 問い 1、問い 2、問い 4 は、機械、借用、コストの問いである。この論文は、そのどれも扱わない。
- 問い 3 が求めるのは、所有する値に依存する型の意味である。この論文が扱うのは、構造規則をすべて持つ依存型理論である。
- 足場の論理層は Lean である。Lean では証明が定義として無関係で、同一性の証明が一意になる。これは一価性と両立しない。この定理は、論理層についても何も言わない。

B 案に進むときに手本になることは二つある。
どちらも読み手の解釈で、論文の主張ではない。

- 定理の形。新しい型理論を作ったら、「この型理論は、この圏論的な構造の内部言語である」を定理として述べたい。この論文の形は、構文的なモデルの圏を型理論的同値で局所化したものと、意味論の側の圏との同値である。Shulman (2023) が未解決と書く統一に答えるときも、答えはこの形で述べることになる。
- 枠組みの限界。表現可能な射は、任意の射に沿った引き戻しで安定である (定義 4.2)。文脈を伸ばす射がこれなので、弱化と縮約が最初から入る。部分構造型をこの枠組みに載せるには、枠組みを変える必要がある。その変え方は、この論文にはない。

読んだ範囲を書く。

- 本文まで読んだのは、1 節から 3 節、4.1 節、5.1 節、5.5 節、5.6 節、注意 5.32 から 5.36 である。
- 4.2 節から 4.4 節と、5.2 節から 5.4 節の証明は追っていない。証明が正しいかは確かめていない。
- Nguyen と Uemura (2025)、Uemura (2023)、Maruyama (2026) は読んでいない。B 案に進むなら、先に Uemura (2023) と Nguyen と Uemura (2025) を読む。

## 参考文献

- Abel, Danielsson, Eriksson. A Graded Modal Dependent Type Theory with a Universe and Erasure, Formalized. ICFP 2023.
- Atkey. Syntax and Semantics of Quantitative Type Theory. LICS 2018.
- Ayoun, Denis, Maksimović, Gardner. A Hybrid Approach to Semi-automated Rust Verification. PLDI 2025.
- Azevedo de Amorim, Hriţcu, Pierce. The Meaning of Memory Safety. POST 2018.
- Benton, Hofmann, Nigam. Proof-Relevant Logical Relations for Name Generation. LMCS 2018.
- Birkedal, Yang. Relational Parametricity and Separation Logic. LMCS 2008.
- Boisseau, Gibbons. What You Needa Know about Yoneda: Profunctor Optics and the Yoneda Lemma. ICFP 2018.
- Boisseau, Nester, Román. Cornering Optics. arXiv:2205.00842, 2022.
- Brotherston, Gorogiannis, Kanovich. Biabduction (and Related Problems) in Array Separation Logic. CADE 2017.
- Dal Lago, Hofmann. Quantitative Models and Implicit Complexity. FSTTCS 2005.
- Diehl, Firsov, Stump. Generic Zero-Cost Reuse for Dependent Types. ICFP 2018.
- Dongol, Hayes, Struth. Convolution, Separation and Concurrency. arXiv:1410.4235, 2014.
- Fu, Kishida, Selinger. Linear Dependent Type Theory for Quantum Programming Languages. LMCS 2022.
- Fu, Xi. A Two-Level Linear Dependent Type Theory. arXiv:2309.08673, 2023.
- Glover, Hoffmann. LFPL: Revisited and Mechanized. LICS 2026.
- Grodin, Li, Harper. Abstraction Functions as Types. POPL 2026. 本文では 2026a と書く。
- Grodin, Chu, Li, Hoffmann, Harper. Potential Functions as Types: A Synthetic Modal Formulation of Amortized Cost. arXiv:2607.08547, 2026. 本文では 2026b と書く。
- Ho, Protzenko. Aeneas: Rust Verification by Functional Translation. ICFP 2022.
- Ho, Fromherz, Protzenko. Sound Borrow-Checking for Rust via Symbolic Semantics. ICFP 2024.
- Hofmann. The Strength of Non-Size Increasing Computation. POPL 2002.
- Jung, Jourdan, Krebbers, Dreyer. RustBelt: Securing the Foundations of the Rust Programming Language. POPL 2018. 本文では 2018a と書く。
- Jung, Krebbers, Jourdan, Bizjak, Birkedal, Dreyer. Iris from the Ground Up: A Modular Foundation for Higher-Order Concurrent Separation Logic. JFP 2018. 本文では 2018b と書く。
- Kapulkin, Lumsdaine. The Homotopy Theory of Type Theories. Advances in Mathematics 337, 2018.
- Kock. Data Types with Symmetries and Polynomial Functors over Groupoids. MFPS 2012.
- Kovács. Closure-Free Functional Programming in a Two-Level Type Theory. ICFP 2024.
- Kovács. Staged Compilation with Two-Level Type Theory. ICFP 2022.
- Leroy. Formal Verification of a Realistic Compiler. CACM 2009.
- Li, Aytac, Johnson-Freyd, Ahmed, Holtzen. A Nominal Approach to Probabilistic Separation Logic. LICS 2024.
- Li, Doenges, Azevedo de Amorim. Fibered Separation Logic: Weakest Preconditions, Universal Constructions, and Local Independence. arXiv:2611.08685, 2026.
- Lucyshyn-Wright. Commutants for Enriched Algebraic Theories and Monads. arXiv:1604.08569, 2016.
- Marshall, Vollmer, Orchard. Linearity and Uniqueness: An Entente Cordiale. ESOP 2022.
- Marshall, Orchard. Functional Ownership through Fractional Uniqueness. OOPSLA 2024.
- Maruyama. Homotopy Type Theory and Elementary ∞-Toposes: Proof of the Internal Language Conjecture. arXiv:2612.00624, 2026.
- Matsushita, Tsukada, Kobayashi. RustHorn: CHC-based Verification for Rust Programs. ESOP 2020.
- Matsushita, Denis, Jourdan, Dreyer. RustHornBelt: A Semantic Foundation for Functional Verification of Rust Programs with Unsafe Code. PLDI 2022.
- Matsushita, Ishii. Pure Borrow: Linear Haskell Meets Rust-Style Borrowing. PLDI 2026.
- Matsushita, Tsukada. Nola: Later-Free Ghost State for Verifying Termination in Iris. PLDI 2025.
- McBride. I Got Plenty o' Nuttin'. A List of Successes That Can Change the World, LNCS 9600, 2016.
- Melliès, Stefanesco. A Game Semantics of Concurrent Separation Logic. MFPS 2017.
- Murawski, Tzevelekos. Block Structure vs Scope Extrusion: Between Innocence and Omniscience. LMCS 2016.
- Nguyen, Uemura. ∞-Type Theories. Higher Structures 9(1), 2025.
- O'Connor ほか. Cogent: Uniqueness Types and Certifying Compilation. JFP 2021.
- O'Connor ほか. COGENT: Certified Compilation for a Functional Systems Language. arXiv:1601.05520, 2016.
- O'Hearn, Pym. The Logic of Bunched Implications. Bulletin of Symbolic Logic, 1999.
- Pédrot, Tabareau. The Fire Triangle: How to Mix Substitution, Dependent Elimination, and Effects. POPL 2020.
- Petrowitsch. Homotopy Type Theory as the Internal Language of Elementary ∞-Toposes. arXiv:2612.10708, 2026.
- Protzenko ほか. Verified Low-Level Programming Embedded in F\*. ICFP 2017.
- Racordon, Shabalin, Zheng, Abrahams, Saeta. Implementation Strategies for Mutable Value Semantics. JOT 2022.
- Reynolds. Separation Logic: A Logic for Shared Mutable Data Structures. LICS 2002.
- Riehl, Shulman. A Type Theory for Synthetic ∞-Categories. Higher Structures 2017.
- Riley. Categories of Optics. arXiv:1809.00738, 2018.
- Shulman. Semantics of Multimodal Adjoint Type Theory. MFPS 2023.
- Stam. Stable Fluids. SIGGRAPH 1999.
- Uemura. A General Framework for the Semantics of Type Theory. MSCS 33(3), 2023.
- Ullrich, de Moura. Counting Immutable Beans: Reference Counting Optimized for Purely Functional Programming. IFL 2019.
- Wadler. Linear Types Can Change the World! Programming Concepts and Methods, 1990.
- Wagner, Gierczak, Marshall, Li, Ahmed. From Linearity to Borrowing. OOPSLA 2025.
- Weiss, Gierczak, Patterson, Ahmed. Oxide: The Essence of Rust. arXiv:1903.00982, 2019.
- Xi. Applied Type System. TYPES 2003.
- Xi. Introduction to Programming in ATS. ATS-Postiats の文書。
