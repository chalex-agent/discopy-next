from dataclasses import dataclass

import pytest

from discopy.lambek import abstract, categorial
from discopy.montague import (
    E, Lexicon, Quantifier, coordinator, determiner,
    intensional_verb, intransitive_verb, negation, proper_noun,
    transitive_verb)
from discopy.peirce.formula import Formula, Prop


def w(word, cat):
    return {"word": word, "cat": cat}


def t(rule, cat, *children):
    return {"type": rule, "cat": cat, "children": list(children)}


THETIS = t("ba", "S[dcl]", w("Thetis", "NP"), t(
    "fa", r"S[dcl]\NP", w("loves", r"(S[dcl]\NP)/NP"),
    t("fa", "NP", w("a", "NP/N"), w("mortal", "N"))))


@dataclass(frozen=True)
class Derivation:
    """ A stand-in for ``bobcat.Derivation``, which needs torch. """
    cat: str
    word: str | None = None
    children: tuple = ()

    def to_tree(self):
        if self.word is not None:
            return {"word": self.word, "cat": self.cat}
        return {"type": "ba" if len(self.children) == 2 else "u",
                "cat": self.cat,
                "children": [child.to_tree() for child in self.children]}


@pytest.mark.parametrize("tree, expected", [
    (THETIS, "E.exists(lambda y: mortal(y) & loves(Thetis, y))"),
    (t("rule", "S[dcl]", t("ba", "S[dcl]", t("u", "NP", w("Dogs", "N")),
                           w("bark", r"S[dcl]\NP")), w(".", ".")),
     "E.exists(lambda y: Dogs(y) & bark(y))"),
    (t("ba", "S[dcl]", t("rule", "NP", w("Alice", "NP"), t(
        "rule", "NP[conj]", w("and", "conj"), w("Bob", "NP"))),
       w("sleep", r"S[dcl]\NP")), "sleep(Alice) & sleep(Bob)"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", t("fc", r"(S[dcl]\NP)/NP",
                              w("will", r"(S[dcl]\NP)/(S[b]\NP)"),
                              w("love", r"(S[b]\NP)/NP")),
        w("Bob", "NP"))), "will(lambda y: love(y, Bob), Alice)"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", w("does", r"(S[dcl]\NP)/(S[b]\NP)"), t(
            "fa", r"S[b]\NP", w("not", r"(S[b]\NP)/(S[b]\NP)"),
            w("sleep", r"S[b]\NP")))), "does(lambda y: ~sleep(y), Alice)"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", w("will", r"(S[dcl]\NP)/(S[b]\NP)"),
        w("sleep", r"S[b]\NP"))), "will(sleep, Alice)"),
    (t("ba", "S[dcl]", t("fa", "NP", w("every", "NP/N"), t(
        "ba", "N", w("man", "N"), t(
            "fa", r"N\N", w("who", r"(N\N)/(S[dcl]\NP)"),
            w("sleeps", r"S[dcl]\NP")))), w("snores", r"S[dcl]\NP")),
     "E.forall(lambda x: man(x) & sleeps(x) <= snores(x))"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", w("not", r"(S[dcl]\NP)/(S[b]\NP)"),
        w("sleep", r"S[b]\NP"))), "~sleep(Alice)"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", w("is", r"(S[dcl]\NP)/(S[adj]\NP)"),
        w("happy", r"S[adj]\NP"))), "happy(Alice)"),
    (t("ba", "S[dcl]", t("fa", "NP", w("the", "NP/N"), t(
        "fa", "N", w("old", "N/N"), w("king", "N"))),
       w("smiles", r"S[dcl]\NP")),
     "E.exists(lambda x: old(x) & king(x) & E.forall(lambda u: "
     "old(u) & king(u) <= Eq(u, x)) & smiles(x))"),
])
def test_bobcat_trees(tree, expected):
    formula = Lexicon()(tree)
    assert isinstance(formula, Formula) and formula.cod == Prop
    assert str(formula) == expected
    diagram = categorial.tree2diagram(tree)
    assert Lexicon()(diagram) == formula
    assert Lexicon()(abstract.Diagram.from_categorial(diagram)) == formula


def test_derivation():
    alice, runs = Derivation("NP", "Alice"), Derivation(r"S[dcl]\NP", "runs")
    derivation = Derivation("S[dcl]", children=(alice, runs))
    assert str(Lexicon()(derivation)) == "runs(Alice)"
    assert Lexicon().tree(derivation).children[0].word == "Alice"


def test_bobcat_derivation():
    bobcat = pytest.importorskip("discopy.lambek.bobcat")
    alice = bobcat.Derivation("NP", word="Alice")
    runs = bobcat.Derivation(r"S[dcl]\NP", word="runs")
    assert str(Lexicon()(bobcat.Derivation(
        "S[dcl]", children=(alice, runs)))) == "runs(Alice)"


def test_categorial_term():
    NP, N, S = map(categorial.Ty, ("NP", "N", "S"))
    every, man, sleeps = (NP << N)("every"), N("man"), (NP >> S)("sleeps")
    formula = Lexicon()(every(man)(sleeps, left=True))
    assert str(formula) == "E.forall(lambda x: man(x) <= sleeps(x))"


def test_spindle_terms():
    NP, N, S, PP = map(abstract.Ty, ("NP", "N", "S", "PP"))
    gave = (NP >> (PP >> (NP >> S)))("gave")
    to, book = (NP >> PP)("to"), N("book")
    a, Alice, Bob = (N >> NP)("a"), NP("Alice"), NP("Bob")
    formula = Lexicon()(gave(a(book))(to(Bob))(Alice))
    assert formula.cod == Prop and not formula.freevars
    assert str(formula) == "gave(lambda Q: E.exists(lambda y: book(y) "\
        "& Q(y)), lambda P: P(Bob), lambda P: P(Alice))"
    ghost = (N >> NP)("N => NP")
    sleeps = (NP >> S)("sleeps")
    formula = Lexicon()(sleeps(ghost(N("dogs"))))
    assert formula.cod == Prop and not formula.freevars


def test_ar_map_and_errors():
    NP, S = abstract.Ty("NP"), abstract.Ty("S")
    runs = (NP >> S)("runs")
    L = Lexicon(ar_map={"runs": intransitive_verb("moves"),
                        NP("Alice"): proper_noun("alice")})
    assert str(L(runs(NP("Alice")))) == "moves(alice)"
    assert str(Lexicon(ob_map={"NP": E}, closed_class=False)(
        runs(NP("Alice")))) == "runs(Alice)"
    for helper, arg in [(determiner, "most"), (transitive_verb, "loves"),
                        (intensional_verb, "de_facto")]:
        with pytest.raises(ValueError):
            helper(arg, "nope") if helper is transitive_verb\
                else helper(arg)
    with pytest.raises(ValueError):
        coordinator("but")
    assert negation(E) is None and coordinator("and", E) is None


def test_tree_draw(tmp_path):
    tree = Lexicon().tree(THETIS)
    assert [leaf.word for leaf in tree.leaves] == [
        "Thetis", "loves", "a", "mortal"]
    assert tree.formula == Lexicon()(THETIS)
    assert tree.children[1].formula.cod == Quantifier >> Prop
    tree.draw(path=tmp_path / "tree.svg", show=False)
    assert (tmp_path / "tree.svg").exists()
    tree.draw(show=False)


def test_readings_dedup():
    NP, N, S = map(abstract.Ty, ("NP", "N", "S"))
    loves = (NP >> (NP >> S))("loves")
    every, a = (N >> NP)("every"), (N >> NP)("a")
    assert len(Lexicon().readings(loves(NP("Bob"))(NP("Alice")))) == 1
    assert len(Lexicon().readings(loves(a(N("x")))(every(N("y"))))) == 2
    first, second = Lexicon().readings(loves(a(N("x")))(a(N("y"))))
    assert first.cod == second.cod == Prop and first != second
    assert repr(Lexicon()).startswith("montague.Lexicon(")
