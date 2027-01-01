# Two groups, two wanted goods: two thirds can always be satisfied

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

Two groups of people divide a set of things. Every thing goes to one of the groups, and all its members can use it. Each
person names two things and is satisfied if the group gets at least one of them. How many people can be satisfied in both
groups at the same time?

E. Segal-Halevi and W. Suksompong [1] asked this in 2017. They proved that at least 3/5 of each group can always be satisfied,
showed that no number above 2/3 is possible, and conjectured that 2/3 can always be attained. The question is also on
Segal-Halevi's public list of open questions [2]. The paper in this repository, [paper.tex](paper.tex), proves the conjecture.

The paper is on Hexagon: [hexagon:2612.07603](https://hexagonmath.org/2612.07603).

## An example

The flats North and South share five things: an atlas, a bike, a chess set, a drum and an easel. Each flat has five tenants, and
each of them names two things.

| North | South |
| --- | --- |
| atlas, drum | atlas, bike |
| atlas, easel | atlas, chess set |
| bike, chess set | bike, drum |
| bike, easel | chess set, easel |
| chess set, drum | drum, easel |

Give the atlas and the bike to North and the other three things to South. In North only the last tenant gets nothing, in South only
the first one. So four of five are satisfied in both flats, and no division does better.

## Why not more than two thirds

Take three things and three people in each group: one wants the first and the second thing, one the first and the third, one the
second and the third. One of the groups gets at most one thing. The person in this group who wants the other two gets
nothing. So in this group only two of three are satisfied.

## The result

For any number of things, any numbers of people and any wishes there is a division with which at least two thirds of each group
are satisfied. The proof also gives a method to find it whose number of steps is bounded by a polynomial.

In the language of graphs: if G1 and G2 are two multigraphs without loops on the same set of vertices, then the vertices can be divided into
two sets P and Q such that Q contains at most a third of the edges of G1 and P contains at most a third of the edges of G2.

## The idea of the proof

- Begin with the division for which the two shares of unsatisfied people have the smallest sum. If both shares are at most 1/3,
  we are done.
- If not, two or three things matter most: without any one of them, the group that loses too much would not lose too much any more.
- Decide first who gets these two or three things. Then a lemma on graphs says when the other things can be cut into parts that are all
  small enough, and an average over the parts finds a good one.
- With three such things there are three ways to begin. If all of them failed, two would fail for the same reason, and in each of the
  six cases a short sum of inequalities shows that this is impossible.

The proof is by hand and does not use a computer.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes about ten seconds. The last line has to be CONFIRMED. The program
tries all divisions for the examples and for all wishes of small groups (up to 6 people for 4 things, up to 5 people for 5 things).
Then it runs the proof as an algorithm on 40,000 instances and tests the inequalities of the proof on the way.

    python3 second_check.py

This takes about 15 seconds and shares no code with the first program. It reads [certificates.json](certificates.json), which contains two
things: for every linear statement of the proof a list of numbers which show that its opposite is impossible, and a second proof
of the last part of the theorem by a case distinction with 596 cases. The program also looks for a counterexample with 3 to 8 things.

## What is still open

- If everybody wants three things and is satisfied with one of them, the best number is between 5/6 and 6/7. A companion
  paper, "Two groups, three wanted goods", proves the 5/6; before that 7/9 was known.
  A later preprint of Z. Meng gives 6/7 if at most 13 different triples are wanted
  ([hexagon:2612.08543](https://hexagonmath.org/2612.08543)). We have not checked the proof.
- For three groups in which everybody wants three things and is satisfied with one of them, it is between 1/3 and 3/5.

The bounds 1/3, 3/5 and 7/9 are in [1]. The paper explains the 6/7.

## Earlier work

- Segal-Halevi and Suksompong [1] introduced the question and proved 3/5. If both groups have the same wishes, they proved 2/3, with an
  idea of K. Edwards [3]. In the language of graphs this case was known since 1993, by a theorem of B. Bollobás and
  A. D. Scott [4]. The new part is the case of different wishes.
- How the work was made is stated in the Acknowledgments of the paper.

1. E. Segal-Halevi and W. Suksompong, [Democratic fair allocation of indivisible goods](https://arxiv.org/abs/1709.02564),
   *Artificial Intelligence* 277 (2019), 103167. The conjecture is Conjecture 3.16 in version 7 on arXiv.
2. E. Segal-Halevi, [Wishlist](https://erelsgl.github.io/pages/en/wishlist/), web page, section "Open Questions in Fair Division".
3. K. Edwards, [answer on Mathematics Stack Exchange](https://math.stackexchange.com/a/2412319), 31 August 2017.
4. B. Bollobás and A. D. Scott, [Judicious partitions of graphs](https://doi.org/10.1007/BF01876314), *Periodica Mathematica
   Hungarica* 26 (1993), 125-137.

## License and citation

Programs and data: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and [LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this
work, use [CITATION.cff](CITATION.cff) or the "Cite this repository" button on GitHub.
