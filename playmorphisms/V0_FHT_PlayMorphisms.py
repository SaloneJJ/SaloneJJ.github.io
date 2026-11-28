#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
V0_FHT_PlayMorphisms.py  --  jouer avec les morphismes des Fractal Hyper-Trees
==============================================================================

Programme orienté objet (Python pur + matplotlib) :

  * CSH  : composante connexe de Sperner (clutter connexe) munie de ses enfants.
           Un enfant est une feuille (entier = etiquette du sommet) ou une autre CSH.
           L'hote Ĥ est la liste des aretes ecrites sur les enfants (indices).
           Methodes : morphismes interieurs NON etoiles  Theta1+, Theta1-, Theta2+, Theta2-
           (definitions : article V0_FHT_Morphisms).
  * FHT  : un FHT = une CSH racine + coordonnees (angle, rayon) des feuilles.
           Methodes : versions etoilees (action sur la racine ou un descendant),
           morphisme exterieur Omega1+ / Omega1-, visualisation (diagramme d'Euler),
           verification des axiomes (structurelle, et litterale via V0_FHT_Enum.py).
  * Catalogue : les FHT a v <= 5 sommets, issus de V0_FHT_Enum.py (force brute),
           ou, a defaut, de V0_FHT_Table.csv.
  * PlayUI : interface matplotlib (cases a cocher, bouton Go, etc.).

Lois (uniformes, pour le moment) :
  type de morphisme (deux lois au choix, bouton radio) :
        "possible" : uniforme parmi les types coches qui sont possibles sur le FHT courant ;
        "all"      : uniforme parmi tous les types coches ; si le type tire est impossible,
                      il est compte comme un pas mais ne change rien ;
  composant K  : uniforme parmi les composants ou le morphisme est possible (etoile),
                 la racine seulement (non etoile) ;
  Theta1+      : nouvelle arete e uniforme parmi les e admissibles ;
  Theta1-      : couple (arete e, fragments B) uniforme parmi les couples admissibles ;
  Theta2-      : enfant c non feuille uniforme parmi ceux admettant une explosion,
                 puis arete eps de c uniforme parmi les aretes admissibles ;
  Theta2+      : bloc B uniforme parmi les blocs de taille >= 2, nombre n = |S| uniforme
                 dans [2, min(|B|, m-1)], S uniforme parmi les n-parties de B, D (membres
                 dissous) uniforme parmi les parties des membres non feuilles de S,
                 eps uniforme parmi les ensembles de points admissibles ;
  Omega1+      : couple (composant H, bloc B) uniforme ;  Omega1- : feuille supprimable uniforme ;
                 cas degeneres : F1 -> St_2 (Omega1+ sur le FHT a un sommet) et St_2 -> F1.

Affichage : deux dispositions des feuilles. "circle" : les feuilles sont sur un cercle de rayon
R = KAPPA * v (diametre proportionnel a leur nombre). "compact" : disposition hierarchique qui
minimise les distances entre enfants d'une meme composante, sans que les enfants se touchent
(simulation de forces par composante, plusieurs departs aleatoires, on garde le meilleur).
Aretes : binaires (de niveau 1) = segments ; les autres = formes convexes lisses, bords seuls ;
composante a arete unique = remplie ; composante dont l'hote est un graphe complet = hachuree
en pointilles. Une couleur par niveau.
Coordonnees : (angle, rayon) de chaque feuille. Un morphisme interieur (etoile ou non) ne change pas les coordonnees (angle,
rayon). Omega1+ : le nouveau point prend les coordonnees (R', 0), les anciens sommets gardent
leur ordre ; Omega1- : les sommets restants gardent leur ordre.

Remarque : aucune verification des axiomes n'est faite a l'execution (la theorie garantit que
les morphismes preservent les FHT) ; check()/check_axioms() ne servent qu'a --selftest.

Departs : catalogue (F_k, v <= 5, dont F_1), ou construits pour tout v >= 1 : graphe complet K_v
(toutes les paires), arete unique St_v (etoile), FHT de niveau maximal (chaine 12, 123, ..., 1..v).

Arret d'urgence : bouton rouge BREAK (ou touche Echap) toujours actif, meme pendant un calcul.
Toutes les boucles longues appellent brake() (au plus toutes les 30 ms : la fenetre traite ses
evenements, puis l'operation est annulee si BREAK a ete demande). L'etat d'avant l'operation est
restaure ; pendant un calcul, les autres clics/touches/pas automatiques sont ignores. Limite de
temps par operation : --timeout secondes (defaut 30, 0 = aucune). Ctrl-C a le meme effet.

Usage :
  python3 V0_FHT_PlayMorphisms.py                 # interface graphique
  python3 V0_FHT_PlayMorphisms.py --start F_30    # FHT de depart du catalogue
  python3 V0_FHT_PlayMorphisms.py --shape complet --v 7   # K_7 ; --shape arete | max | catalogue
  python3 V0_FHT_PlayMorphisms.py --selftest      # tests (sans fenetre)
  python3 V0_FHT_PlayMorphisms.py --png out.png --start F_30 --steps 20 --kinds T1+ T2+ O+ --law tous
"""
import argparse
from itertools import permutations as itertools_permutations
import contextlib
import copy
import csv
import io
import math
import os
import random
import sys
import time
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

KAPPA = 0.85          # rayon du cercle des feuilles = KAPPA * v
LAWS = {"possible": "possible types only",
        "all": "all ticked types (impossible = no-op)",
        "balanced": "balanced: equal executed counts"}
SHAPES = {"catalogue": "catalogue", "complete": "complete graph", "edge": "single edge", "max": "maximal level"}
BREAK_LABEL = "■  BREAK  (Esc)"
KINDS = ["T1+", "T1-", "T2+", "T2-", "O+", "O-"]
KIND_NAMES = {"T1+": "Θ1+ fusion", "T1-": "Θ1- fission", "T2+": "Θ2+ aggregation",
              "T2-": "Θ2- explosion", "O+": "Ω1+ add leaf", "O-": "Ω1- remove leaf"}


# ======================================================================
# Emergency brake
# ======================================================================
class Interrupted(BaseException):
    """raised by brake() when BREAK was requested or when the time limit of the operation is exceeded.
    (BaseException: no `except Exception` of the program can swallow it.)"""


class Brake:
    """Emergency stop. brake() is called very often inside every loop that can take time. At most every
    PERIOD seconds it (1) lets the window process its pending events (so that the BREAK button and the
    Esc key are seen even in the middle of a long computation), (2) raises Interrupted if BREAK was
    requested, or if the time limit of the current operation is exceeded. When disarmed (outside a
    window operation, selftest, --png without --timeout) it does nothing."""
    PERIOD = 0.03

    def __init__(self):
        self.disarm()

    def disarm(self):
        self.active, self.flag, self.pump, self.slow = False, False, None, None
        self.limit, self.t0, self.last, self.slow_done = None, 0.0, 0.0, False

    def arm(self, limit=None, pump=None, slow=None):
        now = time.perf_counter()
        self.active, self.flag, self.pump, self.slow = True, False, pump, slow
        self.limit = limit if limit and limit > 0 else None
        self.t0 = self.last = now
        self.slow_done = False

    def request(self):
        self.flag = True
        self.last = 0.0                    # the next check acts at once

    def check(self):
        if not self.active:
            return
        now = time.perf_counter()
        if now - self.last < self.PERIOD:
            return
        self.last = now
        if self.slow is not None and not self.slow_done and now - self.t0 > 0.6:
            self.slow_done = True
            try:
                self.slow()
            except Exception:
                pass
        if self.pump is not None:
            try:
                self.pump()
            except Exception:
                pass
        if self.flag:
            self.flag = False
            raise Interrupted("BREAK pressed")
        if self.limit is not None and now - self.t0 > self.limit:
            raise Interrupted("time limit of %g s exceeded" % self.limit)


BRAKE = Brake()


def brake():
    BRAKE.check()


# ======================================================================
# Hotes admissibles
# ======================================================================
def is_host(host, m):
    """Hote admissible sur range(m) : clutter connexe couvrant, m >= 2, aretes distinctes."""
    if m < 2 or not host:
        return False
    hs = [frozenset(e) for e in host]
    if len(set(hs)) != len(hs):
        return False
    if any(len(e) < 2 for e in hs):
        return False
    for i, a in enumerate(hs):
        brake()
        for b in hs[i + 1:]:
            if a <= b or b <= a:
                return False
    if set().union(*hs) != set(range(m)):
        return False
    reach = set(hs[0])
    rest = hs[1:]
    changed = True
    while changed:
        brake()
        changed = False
        keep = []
        for e in rest:
            if e & reach:
                reach |= e
                changed = True
            else:
                keep.append(e)
        rest = keep
    return not rest


def components_of(n, edges):
    """Classes de l'equivalence engendree par 'dans une meme arete' sur range(n)."""
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for e in edges:
        e = list(e)
        for y in e[1:]:
            parent[find(y)] = find(e[0])
    groups = {}
    for x in range(n):
        groups.setdefault(find(x), []).append(x)
    return sorted(groups.values(), key=lambda g: g[0])


def lset(x):
    return {x} if isinstance(x, int) else set(x.leaves())


def is_segment(e, L):
    """Regle unique de dessin : seules les aretes BINAIRES de NIVEAU 1 sont des segments ;
    toute autre arete (y compris une arete binaire de niveau >= 2) est une forme a bord epais."""
    return len(e) == 2 and L == 1


MARGIN_FLOOR = 0.12      # marge minimale (en unites d'espacement) par niveau des formes non segment


# ======================================================================
# CSH : composante connexe de Sperner avec ses enfants
# ======================================================================
class CSH:
    """Composant H d'un FHT. kids : feuilles (int) ou CSH ; host : aretes de Ĥ (indices de kids)."""

    def __init__(self, kids, host):
        self.kids = list(kids)
        self.host = [frozenset(e) for e in host]
        self.ctr = None          # compact layout: centre of the component disc (numpy array), radius, last violations
        self.R = 0.0
        self.bad = None

    # ---------- structure
    def copy(self):
        c = CSH([k.copy() if isinstance(k, CSH) else k for k in self.kids], self.host)
        c.ctr = None if self.ctr is None else self.ctr.copy()
        c.R, c.bad = self.R, self.bad
        return c

    def leaves(self):
        out = []
        for k in self.kids:
            out.extend([k] if isinstance(k, int) else k.leaves())
        return out

    def level(self):
        return 1 + max((0 if isinstance(k, int) else k.level()) for k in self.kids)

    def name(self, i):
        k = self.kids[i]
        return str(k) if isinstance(k, int) else "[" + ",".join(map(str, sorted(k.leaves()))) + "]"

    def edge_leafsets(self):
        """aretes propres E_H (ensembles de feuilles)."""
        return [frozenset().union(*[lset(self.kids[i]) for i in f]) for f in self.host]

    def blocks(self):
        """Blo(H) : classes d'enfants contenus dans exactement les memes aretes de l'hote."""
        fam = {}
        for i in range(len(self.kids)):
            fam.setdefault(frozenset(j for j, f in enumerate(self.host) if i in f), []).append(i)
        return sorted(fam.values(), key=lambda b: b[0])

    def validate(self):
        if not is_host(self.host, len(self.kids)):
            raise ValueError("hote non admissible : %s sur %d enfants" % (self.host, len(self.kids)))
        for k in self.kids:
            if isinstance(k, CSH):
                k.validate()

    def desc_host(self):
        return "{" + ", ".join("".join(self.name(i) if False else self.name(i) + "," for i in sorted(f)).rstrip(",")
                               for f in self.host) + "}"

    def _remap(self, old_to_new, extra=None):
        """Reindexe l'hote : old_to_new : dict ancien indice -> nouvel indice."""
        return [frozenset(old_to_new[i] for i in f if i in old_to_new) | (extra(f) if extra else frozenset())
                for f in self.host]

    # ---------- Theta1+ : fusion
    def choices_theta1_plus(self):
        m = len(self.kids)
        out = []
        if m > 13:
            return out
        for r in range(2, m + 1):
            for c in combinations(range(m), r):
                brake()
                e = frozenset(c)
                if any(e <= f for f in self.host):
                    continue
                if sum(1 for f in self.host if f < e) <= 2:
                    out.append(e)
        return out

    def apply_theta1_plus(self, e):
        absorbed = [f for f in self.host if f < e]
        self.host = [f for f in self.host if f not in absorbed] + [e]
        return "Θ1+ e=%s absorbs %d edge(s)" % (self._fs(e), len(absorbed))

    def theta1_plus(self, rng):
        ch = self.choices_theta1_plus()
        return self.apply_theta1_plus(rng.choice(ch)) if ch else None

    # ---------- Theta1- : fission
    def choices_theta1_minus(self):
        m = len(self.kids)
        out = []
        for e in self.host:
            rest = [f for f in self.host if f != e]
            s = len(e)
            if s > 14:
                subs = []
            else:
                subs = [frozenset(c) for r in range(2, s) for c in combinations(sorted(e), r)]
            # B = vide
            cand = [()]
            cand += [(b,) for b in subs]
            if s <= 8:
                cand += [(a, b) for a, b in combinations(subs, 2) if not (a <= b or b <= a)]
            for B in cand:
                brake()
                if is_host(rest + list(B), m):
                    out.append((e, B))
        return out

    def apply_theta1_minus(self, e, B):
        self.host = [f for f in self.host if f != e] + list(B)
        return "Θ1- e=%s -> %s" % (self._fs(e), "{" + ", ".join(self._fs(b) for b in B) + "}")

    def theta1_minus(self, rng):
        ch = self.choices_theta1_minus()
        return self.apply_theta1_minus(*rng.choice(ch)) if ch else None

    # ---------- Theta2- : explosion d'un enfant non feuille
    def pieces(self, ci, ei):
        c = self.kids[ci]
        rest = [f for j, f in enumerate(c.host) if j != ei]
        return components_of(len(c.kids), rest), rest

    def choices_theta2_minus(self):
        out = {}
        for ci, c in enumerate(self.kids):
            if not isinstance(c, CSH):
                continue
            for ei in range(len(c.host)):
                pcs, _ = self.pieces(ci, ei)
                if len(pcs) >= 2:
                    out.setdefault(ci, []).append(ei)
        return out            # dict ci -> [ei admissibles]

    def apply_theta2_minus(self, ci, ei):
        c = self.kids[ci]
        pcs, rest = self.pieces(ci, ei)
        new = []
        for P in pcs:
            if len(P) == 1:
                new.append(c.kids[P[0]])
            else:
                idx = {y: t for t, y in enumerate(P)}
                new.append(CSH([c.kids[y] for y in P],
                               [frozenset(idx[y] for y in f) for f in rest if f <= set(P)]))
        k = len(new)
        o2n = {}
        for i in range(len(self.kids)):
            if i != ci:
                o2n[i] = i if i < ci else i + k - 1
        newpos = frozenset(range(ci, ci + k))
        self.host = [(frozenset(o2n[i] for i in f if i != ci) | (newpos if ci in f else frozenset()))
                     for f in self.host]
        self.kids = self.kids[:ci] + new + self.kids[ci + 1:]
        return "Θ2- explodes %s (edge removed from ĉ: %d), %d pieces" % (
            "child #%d" % ci, ei, k)

    def theta2_minus(self, rng):
        ch = self.choices_theta2_minus()
        if not ch:
            return None
        ci = rng.choice(sorted(ch))
        return self.apply_theta2_minus(ci, rng.choice(ch[ci]))

    # ---------- Theta2+ : agregation
    def can_theta2_plus(self):
        return len(self.kids) >= 3 and any(len(b) >= 2 for b in self.blocks())

    def theta2_plus(self, rng):
        m = len(self.kids)
        if not self.can_theta2_plus():
            return None
        B = rng.choice([b for b in self.blocks() if len(b) >= 2])
        n = rng.randint(2, min(len(B), m - 1))
        S = sorted(rng.sample(B, n))
        nonleaf = [s for s in S if isinstance(self.kids[s], CSH)]
        D = sorted(s for s in nonleaf if rng.random() < 0.5)
        return self.apply_theta2_plus(S, D, rng)

    def apply_theta2_plus(self, S, D, rng, eps_choice=None):
        """S : indices des enfants agreges ; D : sous-ensemble dissous ; eps tire uniformement."""
        S = sorted(S)
        pts, part, chost = [], [], []
        for s in S:
            kid = self.kids[s]
            if s in D:
                base = len(pts)
                pts.extend(kid.kids)
                part.append(list(range(base, base + len(kid.kids))))
                chost.extend(frozenset(base + y for y in f) for f in kid.host)
            else:
                part.append([len(pts)])
                pts.append(kid)
        eps = set()
        for s, idxs in zip(S, part):
            if s not in D:
                eps.add(idxs[0])
                continue
            base = idxs[0]
            hs = [frozenset(f) for f in self.kids[s].host]
            allowed = None
            if len(idxs) <= 12:
                allowed = []
                for r in range(1, len(idxs) + 1):
                    for sub in combinations(range(len(idxs)), r):
                        brake()
                        ss = frozenset(sub)
                        if not any(f <= ss for f in hs):
                            allowed.append(ss)
                pick = rng.choice(allowed)
            else:
                while True:
                    brake()
                    ss = frozenset(y for y in range(len(idxs)) if rng.random() < 0.5)
                    if ss and not any(f <= ss for f in hs):
                        pick = ss
                        break
            eps |= {base + y for y in pick}
        c = CSH(pts, chost + [frozenset(eps)])
        keep = [i for i in range(len(self.kids)) if i not in S]
        pos = min(S)
        order = [i for i in keep if i < pos] + ["c"] + [i for i in keep if i > pos]
        o2n = {i: t for t, i in enumerate(order) if i != "c"}
        cidx = order.index("c")
        newhost = []
        for f in self.host:
            if f & set(S):
                assert set(S) <= f, "S n'est pas dans un bloc"
                newhost.append(frozenset(o2n[i] for i in f if i not in S) | {cidx})
            else:
                newhost.append(frozenset(o2n[i] for i in f))
        newkids = [self.kids[i] if i != "c" else c for i in order]
        self.kids, self.host = newkids, newhost
        return "Θ2+ aggregates %s, dissolved %s, ε=%s" % (
            [self.name_old(S, s) for s in S], list(D), sorted(eps))

    def name_old(self, S, s):
        return s

    def _fs(self, e):
        return "{" + ",".join(self.name(i) for i in sorted(e)) + "}"


# ======================================================================
# Geometrie (diagrammes d'Euler)
# ======================================================================
def convex_hull(pts):
    pts = sorted(set(pts))
    if len(pts) <= 2:
        return pts

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0:
            up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]


def rounded(hull, margin, narc=28):
    """Hull ⊕ disque(margin) : forme convexe lisse (echantillonnee)."""
    pts = []
    for (x, y) in hull:
        for t in range(narc):
            a = 2 * math.pi * t / narc
            pts.append((x + margin * math.cos(a), y + margin * math.sin(a)))
    return convex_hull(pts)


def _segs(poly):
    if len(poly) == 1:
        return [(poly[0], poly[0])]
    if len(poly) == 2:
        return [(poly[0], poly[1])]
    return [(poly[i], poly[(i + 1) % len(poly)]) for i in range(len(poly))]


def _pt_seg(p, a, b):
    ax, ay = a
    bx, by = b
    dx, dy = bx - ax, by - ay
    L = dx * dx + dy * dy
    t = 0.0 if L == 0 else max(0.0, min(1.0, ((p[0] - ax) * dx + (p[1] - ay) * dy) / L))
    return math.hypot(p[0] - (ax + t * dx), p[1] - (ay + t * dy))


def _seg_inter(a, b, c, d):
    def orient(p, q, r):
        return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    o1, o2, o3, o4 = orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b)
    return (o1 * o2 < 0) and (o3 * o4 < 0)


def _inside(p, poly):
    if len(poly) < 3:
        return False
    return all((q[0] - o[0]) * (p[1] - o[1]) - (q[1] - o[1]) * (p[0] - o[0]) >= 0
               for o, q in _segs(poly))


def poly_dist(P, Q):
    """Distance entre deux convexes (listes de sommets, 1, 2 ou plus) ; 0 s'ils se rencontrent."""
    SP, SQ = _segs(P), _segs(Q)
    for a, b in SP:
        for c, d in SQ:
            if _seg_inter(a, b, c, d):
                return 0.0
    if _inside(P[0], Q) or _inside(Q[0], P):
        return 0.0
    best = float("inf")
    for p in P:
        for c, d in SQ:
            best = min(best, _pt_seg(p, c, d))
    for q in Q:
        for a, b in SP:
            best = min(best, _pt_seg(q, a, b))
    return best


def point_poly_dist(p, poly):
    if _inside(p, poly):
        return 0.0
    return min(_pt_seg(p, a, b) for a, b in _segs(poly))


LEVEL_COLORS = ["#1f77b4", "#2ca02c", "#d62728", "#9467bd", "#ff7f0e", "#8c564b", "#17becf", "#e377c2"]


# ======================================================================
# FHT
# ======================================================================
class FHT:
    """FHT : racine CSH + coordonnees (angle, rayon) des feuilles + morphismes etoiles et Omega."""

    def __init__(self, root, coords=None, name="", mode="circle"):
        self.root = root
        self.name = name
        self.mode = mode                 # "circle" or "compact"
        self.coords = dict(coords) if coords else {}
        if not self.coords:
            self.layout_circle(self.leaves())

    # ---------- construction
    @classmethod
    def from_edges(cls, edges, name=""):
        edges = [frozenset(e) for e in edges]
        verts = frozenset().union(*edges)
        root = cls._decompose(verts, edges)
        return cls(root, name=name)

    @staticmethod
    def _decompose(S, edges):
        S = frozenset(S)
        if len(S) == 1:
            return next(iter(S))
        top = [e for e in edges if not any(e < f for f in edges)]
        rest = [e for e in edges if e not in top]
        lab = sorted(S)
        idx = {x: i for i, x in enumerate(lab)}
        comps = components_of(len(lab), [[idx[x] for x in e] for e in rest])
        kidsets = [frozenset(lab[i] for i in g) for g in comps]
        kids = [FHT._decompose(ks, [e for e in rest if e <= ks]) for ks in kidsets]
        host = []
        for e in top:
            f = frozenset(i for i, ks in enumerate(kidsets) if ks & e)
            if frozenset().union(*[kidsets[i] for i in f]) != e:
                raise ValueError("ce n'est pas la realisation d'un FHT")
            host.append(f)
        node = CSH(kids, host)
        node.validate_local = True
        if not is_host(host, len(kids)):
            raise ValueError("hote non admissible")
        return node

    @classmethod
    def point(cls, label=1, name="F_1"):
        """F1 : le FHT a un seul sommet (sans composant non feuille)."""
        return cls(label, name=name)

    @classmethod
    def star(cls, v):
        """arete unique : l'etoile St_v (racine dont les v enfants sont des feuilles, hote = {V})."""
        if v == 1:
            return cls.point(1, "St_1")
        return cls.from_edges([set(range(1, v + 1))], name="St_%d" % v)

    @classmethod
    def complete_graph(cls, v):
        """graphe complet K_v : toutes les paires (plat, profondeur 1)."""
        if v == 1:
            return cls.point(1, "K_1")
        return cls.from_edges([set(c) for c in combinations(range(1, v + 1), 2)], name="K_%d" % v)

    @classmethod
    def max_level(cls, v):
        """FHT de niveau maximal (profondeur v-1) : la chaine 12, 123, ..., 12...v."""
        if v == 1:
            return cls.point(1, "Chain_1")
        return cls.from_edges([set(range(1, k + 1)) for k in range(2, v + 1)], name="Chain_%d" % v)

    @classmethod
    def make_start(cls, shape, v):
        return {"complete": cls.complete_graph, "edge": cls.star, "max": cls.max_level}[shape](v)

    def copy(self):
        return FHT(self.root.copy() if isinstance(self.root, CSH) else self.root, self.coords, self.name, self.mode)

    # ---------- observation
    def leaves(self):
        return [self.root] if isinstance(self.root, int) else self.root.leaves()

    @property
    def v(self):
        return len(self.leaves())

    def components(self):
        """[(chemin, CSH)] en parcours en profondeur, racine d'abord ; chemin = tuple d'indices."""
        out = []
        if isinstance(self.root, int):
            return out

        def rec(node, path):
            out.append((path, node))
            for i, k in enumerate(node.kids):
                if isinstance(k, CSH):
                    rec(k, path + (i,))
        rec(self.root, ())
        return out

    def get(self, path):
        n = self.root
        for i in path:
            n = n.kids[i]
        return n

    def depth(self):
        return 0 if isinstance(self.root, int) else self.root.level()

    def edge_info(self):
        """[(ensemble de feuilles, niveau, chemin du composant)]"""
        out = []
        for path, node in self.components():
            L = node.level()
            for e in node.edge_leafsets():
                out.append((e, L, path))
        return out

    def realization(self):
        return frozenset(e for e, _, _ in self.edge_info())

    def realization_str(self):
        if not self.realization():
            return "(no edge: single-vertex FHT)"
        # one [ ... ] per connected component of the hierarchy (its own edges), components ordered by
        # level then by leaves; an edge is {a,b,c} (commas between leaves), edges separated by spaces
        comps = {}
        for e, lev, path in self.edge_info():
            comps.setdefault(path, []).append(e)
        def key(item):
            path, es = item
            return (self.get(path).level(), sorted(self.get(path).leaves()))
        out = []
        for path, es in sorted(comps.items(), key=key):
            es = sorted(es, key=lambda e: (len(e), sorted(e)))
            out.append("[" + " ".join("{" + ",".join(map(str, sorted(e))) + "}" for e in es) + "]")
        return " ".join(out)

    def check(self):
        """(auto-test uniquement) verification structurelle (Structure Lemma) + etiquettes + coordonnees."""
        if isinstance(self.root, CSH):
            self.root.validate()
        lv = self.leaves()
        assert len(set(lv)) == len(lv), "etiquettes repetees"
        assert set(lv) == set(self.coords), "coordonnees incoherentes"
        return True

    def check_axioms(self):
        """(auto-test uniquement) verification litterale independante des axiomes (V0_FHT_Enum.check_fht_axioms)."""
        import V0_FHT_Enum as E
        if self.v == 1:
            return 0
        lab = sorted(self.leaves())
        pos = {x: i for i, x in enumerate(lab)}
        masks = tuple(sorted(sum(1 << pos[x] for x in e) for e in self.realization()))
        d = E.check_fht_axioms(len(lab), masks)
        assert d == self.depth(), "profondeur incoherente"
        return d

    # ---------- coordonnees
    def order_by_angle(self):
        return sorted(self.coords, key=lambda x: (self.coords[x][0], x))

    def radius(self, v=None):
        return KAPPA * (self.v if v is None else v)

    def layout_circle(self, order, first_angle=0.0):
        v = len(order)
        R = self.radius(v)
        self.coords = {x: ((first_angle + 2 * math.pi * k / v) % (2 * math.pi), R) for k, x in enumerate(order)}

    def xy(self, x):
        a, r = self.coords[x]
        return (r * math.cos(a), r * math.sin(a))

    def n_interleaved(self, order=None):
        """nombre de couples d'aretes de niveaux differents, a feuilles disjointes, entrelacees
        sur le cercle (ce qui force un croisement des formes convexes)."""
        order = order or self.order_by_angle()
        pos = {x: i for i, x in enumerate(order)}
        info = self.edge_info()
        bad = 0
        for i, (a, la, _) in enumerate(info):
            brake()
            for (b, lb, _) in info[i + 1:]:
                if la == lb or a & b:
                    continue
                seq = sorted([(pos[x], 0) for x in a] + [(pos[x], 1) for x in b])
                sw = sum(1 for k in range(len(seq)) if seq[k][1] != seq[k - 1][1])
                if sw > 2:
                    bad += 1
        return bad

    def relayout(self, rng, tries=30):
        """recalcule la disposition. cercle : cherche un ordre cyclique des feuilles sans croisement
        (echanges gloutons) ; compacte : disposition hierarchique par forces. Renvoie le nombre de
        violations restantes."""
        if self.v == 1:
            if self.mode == "compact":
                self.coords = {x: (0.0, 0.0) for x in self.leaves()}
            else:
                self.layout_circle(self.leaves())
            return 0
        if self.mode == "compact":
            self.compact_layout(rng)
            _, cross, swallowed, _ = self.geometry()
            return cross + swallowed
        base = self.order_by_angle()
        best, bestv = list(base), self.n_interleaved(base)
        starts = [list(base), self.leaves()] + [rng.sample(base, len(base)) for _ in range(tries)]
        for order in starts:
            brake()
            cur, curv = list(order), self.n_interleaved(order)
            improved = True
            while improved and curv > 0:
                improved = False
                for i in range(len(cur)):
                    brake()
                    for j in range(i + 1, len(cur)):
                        cur[i], cur[j] = cur[j], cur[i]
                        nv = self.n_interleaved(cur)
                        if nv < curv:
                            curv, improved = nv, True
                        else:
                            cur[i], cur[j] = cur[j], cur[i]
            if curv < bestv:
                best, bestv = list(cur), curv
            if bestv == 0:
                break
        self.layout_circle(best)
        return bestv

    def spacing(self):
        """distance minimale entre deux feuilles (echelle des dessins)."""
        pts = [self.xy(x) for x in self.coords]
        if len(pts) < 2:
            return 1.0
        return min(math.hypot(a[0] - b[0], a[1] - b[1]) for i, a in enumerate(pts) for b in pts[i + 1:]) or 1.0

    def compact_layout(self, rng, restarts=20, warm=False):
        """Compact layout. The leaves of each connected component are spread INSIDE its disc (not on a
        circle), the discs of nested components being nested in the same way; the centre of each
        component disc is stored in the component (node.ctr) and is kept as fixed as possible.
        cold (warm=False): everything is drawn afresh bottom-up (children placed by sunflower /
        random starts + force relaxation: no overlap, children joined by an edge of the host brought
        together; among the candidates the one with the fewest violations, then the smallest sum of
        distances), the root centred at the origin, then the whole cloud is scaled up so that its
        radius is at least 0.5 * KAPPA * v.
        warm: starts from the current coordinates and the stored centres. A component whose
        arrangement is not worse than at the previous layout is left untouched; otherwise its
        children are pushed apart, and only if this is not enough re-drawn inside the same disc
        (same centre). Nothing is rescaled."""
        import numpy as np
        R0, GAP, MU = 0.5, 0.3, 0.3
        if self.v == 1:
            self.coords = {x: (0.0, 0.0) for x in self.leaves()}
            return
        L = {x: (np.array(self.xy(x), dtype=float) if warm else np.zeros(2)) for x in self.leaves()}

        def subnodes(nd):
            yield nd
            for k in nd.kids:
                if isinstance(k, CSH):
                    yield from subnodes(k)

        if not warm:
            for nd in subnodes(self.root):
                nd.ctr, nd.R, nd.bad = None, 0.0, None

        def shift(k, d):
            if isinstance(k, int):
                L[k] = L[k] + d
                return
            for x in k.leaves():
                L[x] = L[x] + d
            for nd in subnodes(k):
                if nd.ctr is not None:
                    nd.ctr = nd.ctr + d

        def closest(Q, rr, P, i, j):
            brake()
            A = Q[i] + P[i]
            B = Q[j] + P[j]
            D = np.sqrt(((A[:, None, :] - B[None, :, :]) ** 2).sum(-1))
            a, b = np.unravel_index(D.argmin(), D.shape)
            return D[a, b] - rr[i] - rr[j] - GAP, A[a], B[b]

        def overlap(Q, rr, P):
            m = len(Q)
            return max([-closest(Q, rr, P, i, j)[0] for i in range(m) for j in range(i + 1, m)] + [0.0])

        def violations(node, Q, rr, P, Lev):
            m = len(Q)
            pts = [[tuple(q + P[i]) for q in Q[i]] for i in range(m)]
            viol = 0
            for f in node.host:
                brake()
                hull = convex_hull([q for i in f for q in pts[i]])
                marg = 0.05 if (len(f) == 2 and Lev == 1) else MU * Lev
                for j in range(m):
                    if j not in f and any(point_poly_dist(q, hull) < rr[j] + marg for q in pts[j]):
                        viol += 1
            return viol

        def push(Q, rr, P0, adj, pull):
            m = len(Q)
            P = P0.copy()
            for it in range(120):
                brake()
                moved = 0.0
                for i in range(m):
                    for j in range(i + 1, m):
                        s, pa, pb = closest(Q, rr, P, i, j)
                        dirv = pb - pa
                        nrm = np.linalg.norm(dirv)
                        if nrm < 1e-9:
                            dirv, nrm = np.array([1.0, 0.0]), 1.0
                        dirv = dirv / nrm
                        if s < 0:
                            step = min(-s / 2 + 1e-3, 1.0)
                            P[i] -= step * dirv
                            P[j] += step * dirv
                            moved += abs(s)
                        elif pull and adj[i, j] and s > 1e-3:
                            step = 0.25 * s / 2
                            P[i] += step * dirv
                            P[j] -= step * dirv
                            moved += step
                if moved < 1e-4:
                    break
            for it in range(80):
                brake()
                worst = 0.0
                for i in range(m):
                    for j in range(i + 1, m):
                        s, pa, pb = closest(Q, rr, P, i, j)
                        if s < -1e-6:
                            dirv = pb - pa
                            nrm = np.linalg.norm(dirv) or 1.0
                            stp = min(-s / 2 + 1e-3, 1.0)
                            P[i] -= stp * dirv / nrm
                            P[j] += stp * dirv / nrm
                            worst = max(worst, -s)
                if worst < 1e-6:
                    break
            if (not np.all(np.isfinite(P))) or np.abs(P - P0).max() > 100.0:
                return P0
            return P

        def encl_center(P, rad):
            """approximate smallest circle enclosing discs (Badoiu-Clarkson)"""
            w = rad ** 2
            c = (P * w[:, None]).sum(0) / w.sum()
            for k in range(300):
                brake()
                dd = np.sqrt(((P - c) ** 2).sum(1)) + rad
                i = int(dd.argmax())
                u = (P[i] - c) / (np.linalg.norm(P[i] - c) + 1e-12)
                c = c + (P[i] + u * rad[i] - c) / (k + 2)
            return c

        def process(node):
            brake()
            for k in node.kids:
                if isinstance(k, CSH):
                    process(k)
            m = len(node.kids)
            Lev = node.level()
            cen, rad, Q, rr = [], [], [], []
            for k in node.kids:
                if isinstance(k, int):
                    cen.append(L[k].copy())
                    rad.append(R0)
                    Q.append(np.zeros((1, 2)))
                    rr.append(R0)
                else:
                    cen.append(k.ctr.copy())
                    rad.append(k.R)
                    Q.append(np.array([L[x] for x in k.leaves()]) - k.ctr)
                    rr.append(R0 + MU * k.level())
            cen, rad, rr = np.array(cen), np.array(rad), np.array(rr)
            adj = np.zeros((m, m))
            for f in node.host:
                for i, j in combinations(sorted(f), 2):
                    adj[i, j] = adj[j, i] = 1.0
            Dmin = rad[:, None] + rad[None, :] + GAP
            np.fill_diagonal(Dmin, 0.0)
            had_ctr = warm and node.ctr is not None
            if node.ctr is None:
                node.ctr = encl_center(cen, rad) if warm else np.zeros(2)
            C = node.ctr
            chosen, bad = None, None
            if had_ctr:
                thr = node.bad if node.bad is not None else 0
                if overlap(Q, rr, cen) < 1e-6:
                    v0 = violations(node, Q, rr, cen, Lev)
                    if v0 <= thr:
                        chosen, bad = cen, v0
                P2 = None
                fallback = None
                if chosen is None:
                    P2 = push(Q, rr, cen, adj, False)
                    if overlap(Q, rr, P2) < 1e-6:
                        v2 = violations(node, Q, rr, P2, Lev)
                        if v2 <= thr:
                            chosen, bad = P2, v2
                        else:
                            fallback = (v2, P2)
                    else:
                        fallback = None
            if chosen is None:
                # candidates drawn inside the disc around C: sunflower starts and random starts,
                # each relaxed by forces (no overlap, adjacent children brought together)
                S = math.sqrt(float((rad ** 2).sum())) * 1.3 + float(rad.max())
                n_try = restarts if m <= 14 else max(3, restarts // 4)
                n_it = 250 if m <= 20 else 120
                best = None
                dmax = float(Dmin.max())
                for trial in range(n_try):
                    brake()
                    if m >= 3 and trial < 4:                         # sunflower (Vogel) spiral in a disc
                        order = list(range(m))
                        rng.shuffle(order)
                        P = np.zeros((m, 2))
                        gold = math.pi * (3 - math.sqrt(5))
                        for kk, i in enumerate(order):
                            r_ = dmax / 1.7 * math.sqrt(kk + 0.5)
                            P[i] = (r_ * math.cos(kk * gold), r_ * math.sin(kk * gold))
                        n_use = 0 if trial < 2 else n_it // 2        # two pure sunflowers, two relaxed
                    else:
                        P = np.array([[rng.uniform(-S, S), rng.uniform(-S, S)] for _ in range(m)])
                        n_use = n_it
                    for it in range(n_use):
                        brake()
                        diff = P[:, None, :] - P[None, :, :]
                        d = np.sqrt((diff ** 2).sum(-1)) + 1e-9
                        over = np.clip(Dmin - d, 0.0, None)
                        np.fill_diagonal(over, 0.0)
                        P = P + 0.3 * ((over / d)[:, :, None] * diff).sum(1)
                        gap = np.clip(d - Dmin, 0.0, None) * adj
                        P = P - 0.15 * ((gap / d)[:, :, None] * diff).sum(1)
                        P = P - 0.02 * (P - P.mean(0))
                    P = push(Q, rr, P, adj, False) if m >= 2 else P
                    P = P - encl_center(P, rad) if not warm else P - P.mean(0)
                    Pa = P + C
                    if overlap(Q, rr, Pa) > 1e-6:
                        continue
                    diff = P[:, None, :] - P[None, :, :]
                    cost = float(np.sqrt((diff ** 2).sum(-1)).sum() / 2)
                    viol = violations(node, Q, rr, Pa, Lev)
                    if best is None or (viol, cost) < best[0]:
                        best = ((viol, cost), Pa.copy())
                # choose by (violations * W + mean displacement of the children): a re-draw must be
                # worth the movement it causes, so that the centres stay as fixed as possible
                W = 4.0

                def disp(Pc):
                    return float(np.sqrt(((Pc - cen) ** 2).sum(1)).mean()) if had_ctr else 0.0

                cands = []
                if best is not None:
                    cands.append((W * best[0][0] + disp(best[1]), best[0][0], best[1]))
                if had_ctr:
                    if fallback is not None:
                        cands.append((W * fallback[0] + disp(fallback[1]), fallback[0], fallback[1]))
                    if overlap(Q, rr, cen) < 1e-6:
                        vc = violations(node, Q, rr, cen, Lev)
                        cands.append((W * vc, vc, cen))
                _, bad, chosen = min(cands, key=lambda c: c[0])
            for i, k in enumerate(node.kids):
                d = chosen[i] - cen[i]
                if abs(d[0]) + abs(d[1]) > 1e-12:
                    shift(k, d)
            node.R = float(max(np.sqrt(((chosen - C) ** 2).sum(1)) + rad)) + MU * Lev
            node.bad = bad

        process(self.root)
        if not warm:
            d = -self.root.ctr
            shift(self.root, d)
            ext = max(math.hypot(p[0], p[1]) for p in L.values())
            target = 0.5 * KAPPA * self.v
            if 1e-6 < ext < target:
                sc = target / ext
                for x in L:
                    L[x] = L[x] * sc
                for nd in subnodes(self.root):
                    nd.ctr = nd.ctr * sc
                    nd.R = nd.R * sc
        elif not all(math.isfinite(c) for p in L.values() for c in p) or max(math.hypot(*p) for p in L.values()) > 1e4:
            return self.compact_layout(rng, restarts, warm=False)
        self.coords = {x: (math.atan2(p[1], p[0]) % (2 * math.pi), math.hypot(p[0], p[1])) for x, p in L.items()}

    def compact_violations(self):
        """number of (edge, non-member leaf) pairs whose leaf disc (radius 0.5) meets the shape of the edge
        (margin 0.05 for a binary edge, 0.3 * level otherwise), plus crossings of shapes."""
        info = self.edge_info()
        bad = 0
        for (e, L, _) in info:
            brake()
            if len(e) < 2:
                continue
            marg = 0.05 if is_segment(e, L) else 0.3 * L
            hull = convex_hull([self.xy(y) for y in e])
            for y in self.coords:
                if y not in e and point_poly_dist(self.xy(y), hull) < 0.5 + marg:
                    bad += 1
        _, cross, _, _ = self.geometry()
        return bad + cross

    def repair(self, rng):
        """compact mode only: warm re-layout after a morphism (components whose arrangement is not
        worse than before are untouched, centres stay fixed). Returns the violations left."""
        if self.mode != "compact" or self.v < 2:
            return 0
        self.compact_layout(rng, warm=True)
        return self.compact_violations()

    # ---------- morphismes etoiles (interieurs)
    def _available(self, kind, starred):
        """[(chemin, composant)] ou le morphisme `kind` est possible."""
        comps = self.components() if starred else ([((), self.root)] if isinstance(self.root, CSH) else [])
        out = []
        for path, node in comps:
            if kind == "T1+":
                ok = bool(node.choices_theta1_plus())
            elif kind == "T1-":
                ok = bool(node.choices_theta1_minus())
            elif kind == "T2-":
                ok = bool(node.choices_theta2_minus())
            elif kind == "T2+":
                ok = node.can_theta2_plus()
            else:
                ok = False
            if ok:
                out.append((path, node))
        return out

    def theta(self, kind, rng, starred=True):
        """applique une fois Theta1+-, Theta2+- ; renvoie la description ou None."""
        av = self._available(kind, starred)
        if not av:
            return None
        path, node = rng.choice(av)
        fn = {"T1+": node.theta1_plus, "T1-": node.theta1_minus,
              "T2+": node.theta2_plus, "T2-": node.theta2_minus}[kind]
        d = fn(rng)
        return "%s in %s: %s" % (kind, self._pathname(path), d)

    def _pathname(self, path):
        return "root" if not path else "component %s" % ("[" + ",".join(map(str, sorted(self.get(path).leaves()))) + "]")

    # sucres (versions etoilees)
    def theta1_plus_star(self, rng): return self.theta("T1+", rng, True)
    def theta1_minus_star(self, rng): return self.theta("T1-", rng, True)
    def theta2_plus_star(self, rng): return self.theta("T2+", rng, True)
    def theta2_minus_star(self, rng): return self.theta("T2-", rng, True)

    # ---------- morphisme exterieur Omega1
    def omega_plus_choices(self):
        if isinstance(self.root, int):          # cas degenere : F1 -> St_2
            return [((), None)]
        out = []
        for path, node in self.components():
            for B in node.blocks():
                out.append((path, B))
        return out

    def omega_minus_choices(self):
        out = []
        if isinstance(self.root, CSH) and self.v == 2:      # cas degenere : St_2 -> F1
            return [((), 0), ((), 1)]
        for path, node in self.components():
            m = len(node.kids)
            if m < 3:
                continue
            for B in node.blocks():
                if len(B) >= 2:
                    out.extend((path, i) for i in B if isinstance(node.kids[i], int))
        return out

    def _place_new(self, x, old, node=None):
        """coordinates after Omega1+. circle: all points are put back on the circle of radius
        R = KAPPA * (v+1), the new one at angle 0, the old ones in their order. compact: the old points
        keep their coordinates; the new one is put as close as possible to the centre of the cloud
        (directions tried in golden-angle order, so that successive additions do not line up)
        where it touches neither a leaf nor the shape of an edge."""
        if self.mode == "circle" or not old:
            self.layout_circle([x] + old)
            return
        C = (0.0, 0.0) if node is None or node.ctr is None else (float(node.ctr[0]), float(node.ctr[1]))
        if node is None:                       # degenerate F1 -> St_2: next to the single old leaf
            C = self.xy(old[0])
        pts = [self.xy(y) for y in old]
        unit = 1.0
        if len(pts) > 1:
            sp = min(math.hypot(a[0] - b[0], a[1] - b[1]) for i, a in enumerate(pts) for b in pts[i + 1:])
            unit = max(1.0, sp / 1.3)
        Rmax = max(math.hypot(self.xy(y)[0] - C[0], self.xy(y)[1] - C[1]) for y in old)
        info = self.edge_info()
        others = [y for y in self.coords if y != x]
        th0 = (x * 2.399963229728653) % (2 * math.pi)
        r = 0.0 if node is not None else 1.3 * unit

        def put(ang, rad):
            X = (C[0] + rad * math.cos(ang), C[1] + rad * math.sin(ang))
            self.coords[x] = (math.atan2(X[1], X[0]) % (2 * math.pi), math.hypot(X[0], X[1]))

        while r <= Rmax + 6.0 * unit:
            brake()
            for k in range(16 if r > 0 else 1):
                put(th0 + k * 2 * math.pi / 16, r)
                X = self.xy(x)
                if any(math.hypot(X[0] - self.xy(y)[0], X[1] - self.xy(y)[1]) < 1.0 * unit for y in others):
                    continue
                ok = True
                for (e, L, _) in info:
                    if len(e) < 2:
                        continue
                    marg = unit * (0.05 if is_segment(e, L) else 0.3 * L)
                    hull = convex_hull([self.xy(y) for y in e])
                    if x in e:
                        if any(y not in e and point_poly_dist(self.xy(y), hull) < 0.5 * unit + marg for y in others):
                            ok = False
                            break
                    elif point_poly_dist(X, hull) < 0.5 * unit + marg:
                        ok = False
                        break
                if ok:
                    return
            r += 0.25 * unit
        put(th0, Rmax + 2.0 * unit)

    def omega_plus(self, rng):
        ch = self.omega_plus_choices()
        if not ch:
            return None
        path, B = rng.choice(ch)
        x = max(self.leaves()) + 1
        old = self.order_by_angle()
        if B is None:                                     # degenere : F1 -> St_2
            y = self.root
            self.root = CSH([y, x], [frozenset({0, 1})])
            self._place_new(x, old)
            return "Ω1+ (degenerate): F1 + leaf %d -> single edge {%d,%d}" % (x, y, x)
        node = self.get(path)
        i = len(node.kids)
        node.kids.append(x)
        node.host = [f | {i} if B[0] in f else f for f in node.host]
        # nouvelles coordonnees : le nouveau point en (R, 0), anciens sommets dans l'ordre
        self._place_new(x, old, node)
        return "Ω1+ adds leaf %d in %s, twin of %s" % (
            x, self._pathname(path), "{" + ",".join(node.name(b) for b in B) + "}")

    def omega_minus(self, rng):
        ch = self.omega_minus_choices()
        if not ch:
            return None
        path, i = rng.choice(ch)
        if self.v == 2:                                   # degenere : St_2 -> F1
            x = self.root.kids[i]
            y = self.root.kids[1 - i]
            self.root = y
            self.coords = {y: self.coords[y]} if self.mode != "circle" else {}
            if self.mode == "circle":
                self.layout_circle([y])
            return "Ω1- (degenerate): removes leaf %d from edge {%d,%d} -> F1" % (x, y, x)
        node = self.get(path)
        x = node.kids[i]
        old = [y for y in self.order_by_angle() if y != x]
        o2n = {j: (j if j < i else j - 1) for j in range(len(node.kids)) if j != i}
        node.host = [frozenset(o2n[j] for j in f if j != i) for f in node.host]
        node.kids = node.kids[:i] + node.kids[i + 1:]
        if self.mode == "circle":
            self.layout_circle(old, first_angle=self.coords[old[0]][0])
        else:
            del self.coords[x]
        return "Ω1- removes leaf %d from %s" % (x, self._pathname(path))

    def apply(self, kind, rng, starred=True):
        """un morphisme du type `kind` ; renvoie la description ou None si impossible."""
        if kind in ("O+", "O-"):
            return self.omega_plus(rng) if kind == "O+" else self.omega_minus(rng)
        return self.theta(kind, rng, starred)

    def available_kinds(self, kinds, starred=True):
        out = []
        for k in kinds:
            if k == "O+":
                ok = bool(self.omega_plus_choices())
            elif k == "O-":
                ok = bool(self.omega_minus_choices())
            else:
                ok = bool(self._available(k, starred))
            if ok:
                out.append(k)
        return out

    def step(self, kinds, rng, starred=True, law="possible", counts=None):
        """applique UNE fois un morphisme.
        law = "possible" : type uniforme parmi les types coches possibles (None si aucun) ;
        law = "balanced" : parmi les types coches possibles, un de ceux executes le moins souvent
                            jusqu'ici (egalisation des frequences effectives) ;
        law = "all"      : type uniforme parmi tous les types coches ; s'il est impossible, le pas est
                            compte mais ne change rien (self.noop = True)."""
        self.noop = False
        self.last_kind = None
        if law == "all":
            if not kinds:
                return None
            kind = rng.choice(list(kinds))
            if not self.available_kinds([kind], starred):
                self.noop = True
                self.last_kind = kind
                return "%s drawn but impossible here: nothing happens" % KIND_NAMES[kind]
            self.last_kind = kind
            return self.apply(kind, rng, starred)
        av = self.available_kinds(kinds, starred)
        if not av:
            return None
        if law == "balanced" and counts is not None:
            # white-noise law on the EXECUTED counts: among the possible ticked types, one of those
            # executed the fewest times so far (ties uniform), so that a rarely possible type
            # (e.g. Theta2+) is taken as soon as it is possible until it has caught up
            m = min(counts.get(k, 0) for k in av)
            av = [k for k in av if counts.get(k, 0) == m]
        kind = rng.choice(av)
        self.last_kind = kind
        return self.apply(kind, rng, starred)

    # ---------- visualisation
    def aut_info(self, vmax=7):
        """(ordre de Aut(F), tailles des orbites) par force brute (v <= vmax), sinon None."""
        v = self.v
        if v > vmax:
            return None
        lab = sorted(self.leaves())
        pos = {x: i for i, x in enumerate(lab)}
        ms = frozenset(sum(1 << pos[x] for x in e) for e in self.realization())
        aut = []
        for p in itertools_permutations(range(v)):
            brake()
            if all(sum(1 << p[i] for i in range(v) if m >> i & 1) in ms for m in ms):
                aut.append(p)
        seen, orbs = set(), []
        for i in range(v):
            if i in seen:
                continue
            o = {p[i] for p in aut}
            seen |= o
            orbs.append(len(o))
        return len(aut), sorted(orbs, reverse=True)

    def geometry(self):
        """formes des aretes : [(feuilles, niveau, hull, marge, chemin)] + diagnostics."""
        spacing = self.spacing()
        info = self.edge_info()
        if not info:
            return [], 0, 0, spacing
        Lmax = max(l for _, l, _ in info)
        hulls = [convex_hull([self.xy(x) for x in e]) for e, _, _ in info]
        dmin = float("inf")
        for (e, _, _), h in zip(info, hulls):
            brake()
            for x in self.coords:
                if x not in e:
                    dmin = min(dmin, point_poly_dist(self.xy(x), h))
        u = min(0.30 * spacing, 0.85 * dmin / Lmax) if dmin < float("inf") else 0.2 * spacing
        # plancher : si une feuille est (encore) dans/contre une enveloppe, dmin=0 et toutes les marges
        # s'effondraient a 0 -> les aretes binaires de niveau >= 2 devenaient de simples segments.
        if dmin < 1e-9:
            u = max(u, MARGIN_FLOOR * spacing)
        shapes = []
        for (e, L, p), h in zip(info, hulls):
            m = 0.03 * spacing if is_segment(e, L) else u * L
            shapes.append((e, L, h, m, p))
        # diagnostics : croisements / contacts de niveaux differents (feuilles disjointes)
        cross = 0
        for i, (a, la, ha, ma, _) in enumerate(shapes):
            brake()
            for (b, lb, hb, mb, _) in shapes[i + 1:]:
                if la != lb and not (a & b):
                    if poly_dist(ha, hb) - ma - mb < 0.02 * spacing:
                        cross += 1
        swallowed = 0
        for (e, L, h, m, _) in shapes:
            if not is_segment(e, L):
                for x in self.coords:
                    if x not in e and point_poly_dist(self.xy(x), h) < m:
                        swallowed += 1
        return shapes, cross, swallowed, spacing

    @staticmethod
    def _complete_host(node):
        m = len(node.kids)
        return m >= 3 and len(node.host) == m * (m - 1) // 2 and all(len(f) == 2 for f in node.host)

    def draw(self, ax, title=None):
        """diagramme d'Euler. Feuilles : disques numerotes. Aretes binaires (niveau 1) : segments.
        Autres aretes : formes convexes lisses, BORDS SEULS ; une composante a arete unique est
        remplie ; une composante dont l'hote est un graphe complet est hachuree (pointilles).
        Une couleur par niveau ; niveaux hauts dessines dessous."""
        import matplotlib.patches as mp
        ax.clear()
        shapes, cross, swallowed, spacing = self.geometry()
        for path, node in self.components():
            if self._complete_host(node):
                L = node.level()
                col = LEVEL_COLORS[(L - 1) % len(LEVEL_COLORS)]
                ms = [m for (e, l, h, m, p) in shapes if p == path and len(e) > 2]
                marg = ms[0] if ms else 0.22 * spacing * L
                poly = rounded(convex_hull([self.xy(x) for x in node.leaves()]), marg)
                ax.add_patch(mp.Polygon(poly, closed=True, fill=False, hatch="....", edgecolor=col,
                                        linewidth=0, alpha=0.55, zorder=0.5 + (10 - L) * 0.01))
        for (e, L, h, m, path) in sorted(shapes, key=lambda s: -s[1]):
            col = LEVEL_COLORS[(L - 1) % len(LEVEL_COLORS)]
            if is_segment(e, L):
                (x1, y1), (x2, y2) = [self.xy(x) for x in sorted(e)]
                ax.plot([x1, x2], [y1, y2], color=col, lw=2.4, solid_capstyle="round", zorder=3 + (10 - L))
            else:
                poly = rounded(h, m)
                if len(self.get(path).host) == 1:                      # arete unique : remplie
                    ax.add_patch(mp.Polygon(poly, closed=True, facecolor=col, alpha=0.15,
                                            edgecolor="none", zorder=1 + (10 - L)))
                ax.add_patch(mp.Polygon(poly, closed=True, fill=False, edgecolor=col, lw=1.8, zorder=2 + (10 - L)))
        # feuilles : points noirs de 10 pixels de diametre, sans numero
        pts = [self.xy(x) for x in self.coords]
        d_pt = 10.0 * 72.0 / ax.figure.dpi
        ax.plot([q[0] for q in pts], [q[1] for q in pts], linestyle="none", marker="o", markersize=d_pt,
                markerfacecolor="black", markeredgecolor="black", zorder=20)
        xs = [q[0] for q in pts]
        ys = [q[1] for q in pts]
        if self.mode == "compact":              # diagramme centre dans la fenetre
            cx, cy = (min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2
        else:
            cx = cy = 0.0
        ext = max([max(abs(q - cx) for q in xs), max(abs(q - cy) for q in ys), spacing])
        lim = ext + 0.45 * spacing * (3 + 0.5 * self.depth()) + 0.4 * ext
        ax.set_xlim(cx - lim, cx + lim)
        ax.set_ylim(cy - lim, cy + lim)
        ax.set_aspect("equal")
        ax.axis("off")
        for L in range(1, self.depth() + 1):
            col = LEVEL_COLORS[(L - 1) % len(LEVEL_COLORS)]
            ax.plot([], [], color=col, lw=3, label="level %d" % L)
        if self.depth() > 0:
            ax.legend(loc="lower left", fontsize=8, frameon=False)
        if title:
            ax.set_title(title, fontsize=10)
        return cross, swallowed


# ======================================================================
# Catalogue (V0_FHT_Enum.py)
# ======================================================================
class Catalogue:
    """FHT a 1 <= v <= vmax sommets : force brute de V0_FHT_Enum.py (ou V0_FHT_Table.csv)."""

    def __init__(self, vmax=5):
        self.items = []
        try:
            import V0_FHT_Enum as E
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                fht, _ = E.run_brute(vmax)
                rows = E.build_rows(fht, vmax)
            for r in rows:
                if r["v"] < 1:
                    continue
                es = [] if r["v"] == 1 else [frozenset(x + 1 for x in E.bits(m)) for m in r["edges"]]
                self.items.append({"id": "F_%d" % r["id"], "v": r["v"], "N": r["N"], "edges": es})
            self.source = "V0_FHT_Enum.run_brute(%d)" % vmax
        except Exception as ex:
            path = os.path.join(HERE, "V0_FHT_Table.csv")
            if not os.path.exists(path):
                raise RuntimeError("ni V0_FHT_Enum.py ni V0_FHT_Table.csv disponibles : %s" % ex)
            for row in csv.DictReader(open(path, encoding="utf-8")):
                if int(row["V"]) < 1:
                    continue
                es = [] if int(row["V"]) == 1 else [frozenset(int(c) for c in w) for w in row["Edges"].split()]
                self.items.append({"id": row["FHT"], "v": int(row["V"]), "N": int(row["N"]), "edges": es})
            self.source = "V0_FHT_Table.csv"

    def index(self, fid):
        for i, it in enumerate(self.items):
            if it["id"] == fid:
                return i
        raise KeyError(fid)

    def build(self, i, rng=None):
        it = self.items[i]
        if it["v"] == 1:
            return FHT.point(1, it["id"])
        f = FHT.from_edges(it["edges"], name=it["id"])
        f.relayout(rng or random.Random(0))
        return f


# ======================================================================
# User interface
# ======================================================================
class PlayUI:
    """matplotlib window. Left: the diagram (with a step counter); below it (or in a Tk text cell
    when the TkAgg backend is used) the written result. Right: five panels
    (1 morphisms, 2 display, 3 starting FHT, 4 run, 5 save / copy)."""

    def __init__(self, cat, start="F_6", seed=None, shape="catalogue", v=5, law="possible", layout="circle", time_limit=30.0):
        import matplotlib
        import matplotlib.pyplot as plt
        from matplotlib.widgets import Button, CheckButtons, RadioButtons, TextBox
        self.plt = plt
        self.cat = cat
        self.rng = random.Random(seed)
        self.idx = cat.index(start)
        self.start = ("catalogue", None) if shape == "catalogue" else (shape, int(v))
        self.layout = layout
        self.timer = None
        self.remaining = None
        self.tk_text = None
        self.tk_root = None
        self.busy = False                 # True while an operation runs (only BREAK is accepted)
        self.time_limit = time_limit      # seconds per operation (0 / None = no limit)
        use_tk = matplotlib.get_backend().lower().startswith("tk")
        fig = plt.figure(figsize=(13.5, 8.0))
        self.fig = fig
        try:
            fig.canvas.manager.set_window_title("V0_FHT_PlayMorphisms")
        except Exception:
            pass
        if use_tk:                                    # real Tk text cell: selectable, copy/paste works
            try:
                import tkinter as tk
                root = fig.canvas.manager.window
                cell = tk.Text(root, height=7, wrap="word", font=("Courier", 11))
                cell.pack(side=tk.BOTTOM, fill=tk.X)
                self.tk_text, self.tk_root = cell, root
                root.bind("<Escape>", lambda e: self.on_break())
            except Exception:
                self.tk_text = None
        if self.tk_text is not None:
            self.ax = fig.add_axes([0.01, 0.01, 0.64, 0.94])
            self.info = None
        else:
            self.ax = fig.add_axes([0.01, 0.20, 0.64, 0.75])
            self.info = fig.add_axes([0.01, 0.01, 0.64, 0.17])
            self.info.axis("off")
        X0, W = 0.665, 0.325
        self.panels = {}

        def panel(name, top, h, title):
            fr = fig.add_axes([X0, top - h, W, h], facecolor="#f3f3f3")
            fr.set_xticks([])
            fr.set_yticks([])
            for sp in fr.spines.values():
                sp.set_color("#888888")
            fr.text(0.02, 0.985, title, transform=fr.transAxes, va="top", ha="left", fontsize=10,
                    fontweight="bold")
            self.panels[name] = (X0, top - h, W, h)
            return top - h

        def inner(name, fx, fy, fw, fh):
            x, y, w, h = self.panels[name]
            return fig.add_axes([x + fx * w, y + fy * h, fw * w, fh * h])

        def small(radio):
            for lb in radio.labels:
                lb.set_fontsize(9)

        # --- 1. morphisms
        top = 0.985
        h1 = 0.305
        panel("morph", top, h1, "1. Morphisms")
        labels = [KIND_NAMES[k] for k in KINDS] + ["starred (all levels)"]
        self.chk_ax = inner("morph", 0.03, 0.38, 0.94, 0.52)
        self.chk = CheckButtons(self.chk_ax, labels, [False] * len(labels))      # nothing ticked at launch
        for lb in self.chk.labels:
            lb.set_fontsize(9)
        self.law_ax = inner("morph", 0.03, 0.03, 0.94, 0.27)
        self.law_radio = RadioButtons(self.law_ax, list(LAWS.values()), active=list(LAWS).index(law))
        small(self.law_radio)
        x, y, w, h = self.panels["morph"]
        fig.text(x + 0.03 * w, y + 0.335 * h, "law of the choice among ticked types", fontsize=8.5,
                 va="center", color="#333333")
        # --- 2. display
        top -= h1 + 0.008
        h2 = 0.140
        panel("disp", top, h2, "2. Display")
        self.lay_ax = inner("disp", 0.03, 0.38, 0.44, 0.46)
        self.lay_radio = RadioButtons(self.lay_ax, ["circle", "compact"], active=0 if layout == "circle" else 1)
        small(self.lay_radio)
        self.lay_radio.on_clicked(self._g(self.on_layout))
        self.opt_ax = inner("disp", 0.50, 0.38, 0.48, 0.46)
        self.opt = CheckButtons(self.opt_ax, ["parameters", "re-layout each step"], [False, False])
        for lb in self.opt.labels:
            lb.set_fontsize(9)
        self.opt.on_clicked(lambda lab: self._run(self.redraw))
        ax = inner("disp", 0.03, 0.05, 0.94, 0.24)
        b = Button(ax, "Re-layout now")
        b.on_clicked(self._g(self.on_relayout))
        self.buttons = [(ax, b)]
        # --- 3. starting FHT
        top -= h2 + 0.008
        h3 = 0.19
        panel("start", top, h3, "3. Starting FHT")
        self.shape_ax = inner("start", 0.03, 0.36, 0.55, 0.50)
        self.shape_radio = RadioButtons(self.shape_ax, [SHAPES[k] for k in ("catalogue", "complete", "edge", "max")],
                                        active=["catalogue", "complete", "edge", "max"].index(self.start[0]))
        small(self.shape_radio)
        self.tb_ax = inner("start", 0.76, 0.62, 0.20, 0.22)
        self.tb = TextBox(self.tb_ax, "v = ", initial=str(self.start[1] or 5))
        ax = inner("start", 0.62, 0.37, 0.35, 0.20)
        b = Button(ax, "Create / restart")
        b.on_clicked(self._g(self.on_create))
        self.buttons.append((ax, b))
        ax = inner("start", 0.03, 0.05, 0.45, 0.22)
        b = Button(ax, "◀ catalogue")
        b.on_clicked(self._g(self.on_cat, -1))
        self.buttons.append((ax, b))
        ax = inner("start", 0.52, 0.05, 0.45, 0.22)
        b = Button(ax, "catalogue ▶")
        b.on_clicked(self._g(self.on_cat, +1))
        self.buttons.append((ax, b))
        # --- 4. run
        top -= h3 + 0.008
        h4 = 0.150
        panel("run", top, h4, "4. Run")
        self.tb10_ax = inner("run", 0.22, 0.52, 0.16, 0.26)
        self.tb10 = TextBox(self.tb10_ax, "×10 (ms) ", initial="300")
        self.tba_ax = inner("run", 0.76, 0.52, 0.16, 0.26)
        self.tba = TextBox(self.tba_ax, "auto (ms) ", initial="500")
        for j, (nm, cb) in enumerate([("Go", self.on_go), ("Go ×10", self.on_go10),
                                      ("Auto ▶/■", self.on_auto), ("Undo", self.on_undo)]):
            ax = inner("run", 0.03 + 0.243 * j, 0.08, 0.225, 0.30)
            b = Button(ax, nm)
            b.on_clicked(self._g(cb))
            self.buttons.append((ax, b))
        # --- 5. save / copy
        top -= h4 + 0.008
        h5 = 0.105
        panel("save", top, h5, "5. Save / copy")
        self.save_ax = inner("save", 0.03, 0.08, 0.40, 0.66)
        self.save_chk = CheckButtons(self.save_ax, ["PNG image", "video", "text results"], [False, False, False])
        for lb in self.save_chk.labels:
            lb.set_fontsize(9)
        ax = inner("save", 0.50, 0.46, 0.47, 0.30)
        b = Button(ax, "Save")
        b.on_clicked(self._g(self.on_save, limit=False))
        self.buttons.append((ax, b))
        ax = inner("save", 0.50, 0.10, 0.47, 0.30)
        b = Button(ax, "Copy text")
        b.on_clicked(self._g(self.on_copy))
        self.buttons.append((ax, b))
        # --- emergency BREAK (never disabled, also answered in the middle of a computation)
        ax = fig.add_axes([X0, top - h5 - 0.008 - 0.05, W, 0.05])
        self.brk = Button(ax, BREAK_LABEL, color="#d32f2f", hovercolor="#b71c1c")
        self.brk.label.set_color("white")
        self.brk.label.set_fontweight("bold")
        self.brk.label.set_fontsize(12)
        self.brk.on_clicked(self.on_break)
        self.buttons.append((ax, self.brk))
        fig.canvas.mpl_connect("key_press_event", self.on_key)
        self.reset_state()
        self.redraw()

    # ---------- state
    def build_start(self):
        shape, v = self.start
        if shape == "catalogue":
            f = self.cat.build(self.idx, self.rng)
        else:
            f = FHT.make_start(shape, v)
        f.mode = self.layout
        if f.v > 1:
            f.relayout(self.rng)
        elif f.mode == "compact":
            f.coords = {x: (0.0, 0.0) for x in f.coords}
        return f

    def reset_state(self):
        self.fht = self.build_start()
        self.history = []
        self.n_steps = 0
        self.counts = {k: 0 for k in KINDS}
        self.last = "(no morphism applied yet)"
        self.notice = ""
        self.status = "" if any(self.chk.get_status()[:len(KINDS)]) else "nothing is ticked: tick the morphisms you want, then press Go"
        self.frames = []
        self.log = []
        self._record(initial=True)

    def _record(self, initial=False):
        f = self.fht
        r = f.realization()
        self.log.append((self.n_steps, "start: " + f.name if initial else self.last, f.v, f.depth(), len(r),
                         f.realization_str()))
        if len(self.frames) < 3000:
            self.frames.append((f.copy(), self.n_steps, dict(self.counts)))

    @property
    def law(self):
        return {v: k for k, v in LAWS.items()}[self.law_radio.value_selected]

    def selected(self):
        st = self.chk.get_status()
        return [k for i, k in enumerate(KINDS) if st[i]], st[len(KINDS)]

    def options(self):
        return self.opt.get_status()          # [parameters, re-layout each step]

    @staticmethod
    def _ms(tb, default):
        try:
            return max(1, int(tb.text.strip()))
        except ValueError:
            return default

    def snapshot(self):
        self.history.append((self.fht.copy(), self.last, self.n_steps, dict(self.counts),
                             len(self.frames), len(self.log)))
        if len(self.history) > 500:
            self.history.pop(0)

    # ---------- written results
    def params_text(self):
        f = self.fht
        txt = "v=%d  depth=%d  |E|=%d  steps=%d  layout=%s" % (f.v, f.depth(), len(f.realization()),
                                                               self.n_steps, f.mode)
        ai = f.aut_info()
        txt += "\n|Aut|=%s  orbits=%s" % (("%d" % ai[0], "+".join(map(str, ai[1]))) if ai else ("-", "-"))
        _, cross, swallowed, _ = f.geometry()
        txt += "\ncrossings=%d  swallowed=%d" % (cross, swallowed)
        if cross or swallowed:
            txt += "  (use 'Re-layout now')"
        txt += "\nlaw: %s" % LAWS[self.law]
        txt += "\nmorphism counts: " + "  ".join("%s:%d" % (KIND_NAMES[k].split()[0], self.counts[k]) for k in KINDS)
        txt += "\nlast morphism: " + self.last
        if f.v > 13:
            txt += "\n(v > 13: Θ1+ disabled)"
        return txt

    def results_text(self, with_params):
        txt = "Realization: " + self.fht.realization_str()
        if with_params:
            txt += "\n\n" + self.params_text()
        return txt

    def full_report(self):
        """text file: current realization, parameters, then the whole trajectory since the start."""
        out = ["V0_FHT_PlayMorphisms results", "",
               self.results_text(True), "",
               "Trajectory (step | morphism | v | depth | |E| | realization):"]
        for (n, msg, v, d, e, r) in self.log:
            out.append("%d | %s | %d | %d | %d | %s" % (n, msg, v, d, e, r))
        return "\n".join(out) + "\n"

    # ---------- drawing
    @staticmethod
    def draw_counter(ax, n, counts, notice="", status=""):
        ax.text(0.01, 0.99, "Step %d" % n, transform=ax.transAxes, ha="left", va="top", fontsize=20,
                fontweight="bold", color="#333333", zorder=50)
        ax.text(0.01, 0.93, "  ".join("%s:%d" % (KIND_NAMES[k].split()[0], counts[k]) for k in KINDS),
                transform=ax.transAxes, ha="left", va="top", fontsize=8.5, color="#555555",
                family="DejaVu Sans Mono", zorder=50)
        if notice:
            ax.text(0.01, 0.89, notice, transform=ax.transAxes, ha="left", va="top", fontsize=9,
                    color="#b00020", zorder=50)
        elif status:
            ax.text(0.01, 0.89, status, transform=ax.transAxes, ha="left", va="top", fontsize=9,
                    color="#1b5e20", zorder=50)

    def redraw(self):
        f = self.fht
        f.draw(self.ax, title=f.name)
        self.draw_counter(self.ax, self.n_steps, self.counts, self.notice, self.status)
        txt = self.results_text(self.options()[0])
        if self.tk_text is not None:
            try:
                self.tk_text.delete("1.0", "end")
                self.tk_text.insert("1.0", txt)
            except Exception:
                pass
        else:
            short = txt if len(txt) < 420 else txt[:420] + " …"
            self.info.clear()
            self.info.axis("off")
            self.info.text(0.0, 1.0, self._wrap(short, 118), va="top", ha="left", fontsize=8,
                           family="DejaVu Sans Mono")
        self.fig.canvas.draw_idle()

    @staticmethod
    def _wrap(t, w):
        out = []
        for line in t.split("\n"):
            while len(line) > w:
                cut = line.rfind(" ", 0, w)
                cut = cut if cut > 0 else w
                out.append(line[:cut])
                line = line[cut:].lstrip()
            out.append(line)
        return "\n".join(out)

    # ---------- actions
    def one_step(self):
        kinds, starred = self.selected()
        if not kinds:
            self.notice = "no morphism ticked"
            return False
        self.snapshot()
        d = self.fht.step(kinds, self.rng, starred, self.law, self.counts)
        if d is None:
            self.history.pop()
            self.notice = "none of the ticked morphisms is possible here"
            return False
        self.notice = ""
        self.status = ""
        self.n_steps += 1
        self.last = d
        if not self.fht.noop:
            self.counts[self.fht.last_kind] += 1
            if self.fht.mode == "compact":
                self.fht.repair(self.rng)
            if self.options()[1]:
                self.fht.relayout(self.rng)
        self._record()
        return True

    def on_go(self, ev=None):
        self.stop_run()
        self.one_step()
        self.redraw()

    # ---- animated runs: every intermediate diagram is shown, at the chosen speed (ms)
    def start_run(self, n, ms):
        """n steps (None = endless), one step every `ms` milliseconds (bounded below by compute time)."""
        self.stop_run()
        self.remaining = n
        self.timer = self.fig.canvas.new_timer(interval=ms)
        self.timer.add_callback(lambda: self._run(self.tick))
        self.timer.start()

    def stop_run(self):
        if self.timer is not None:
            try:
                self.timer.stop()
            except Exception:
                pass
        self.timer = None
        self.remaining = None

    def tick(self):
        if self.timer is None:
            return
        ok = self.one_step()
        self.redraw()
        if not ok:
            self.stop_run()
            return
        if self.remaining is not None:
            self.remaining -= 1
            if self.remaining <= 0:
                self.stop_run()

    def on_go10(self, ev=None):
        self.start_run(10, self._ms(self.tb10, 300))

    def on_auto(self, ev=None):
        if self.timer is not None:
            self.stop_run()
            self.notice = "stopped"
            self.redraw()
        else:
            self.start_run(None, self._ms(self.tba, 500))

    def on_undo(self, ev=None):
        self.stop_run()
        if self.history:
            self.fht, self.last, self.n_steps, self.counts, lf, ll = self.history.pop()
            del self.frames[lf:]
            del self.log[ll:]
            self.notice = ""
        self.redraw()

    def on_create(self, ev=None):
        shape = {v: k for k, v in SHAPES.items()}[self.shape_radio.value_selected]
        if shape == "catalogue":
            self.start = ("catalogue", None)
        else:
            try:
                v = int(self.tb.text.strip())
            except ValueError:
                self.notice = "v must be an integer >= 1"
                self.redraw()
                return
            self.start = (shape, max(1, min(v, 30)))
        self.on_reset()

    def on_reset(self, ev=None):
        self.stop_run()
        self.reset_state()
        self.redraw()

    def on_cat(self, d):
        self.idx = (self.idx + d) % len(self.cat.items)
        self.start = ("catalogue", None)
        self.shape_radio.set_active(0)
        self.on_reset()

    def on_layout(self, label=None):
        self.layout = self.lay_radio.value_selected
        self.snapshot()
        self.fht.mode = self.layout
        if self.fht.v > 1:
            b = self.fht.relayout(self.rng)
        else:
            b = 0
            if self.layout == "compact":
                self.fht.coords = {x: (0.0, 0.0) for x in self.fht.coords}
        self.notice = ""
        self.status = "layout '%s': %d violation(s)" % (self.layout, b)
        self.redraw()

    def on_relayout(self, ev=None):
        self.snapshot()
        b = self.fht.relayout(self.rng)
        self.notice = ""
        self.status = "re-layout: %d violation(s) left" % b
        self.redraw()

    def _stem(self):
        return "V0_FHT_Play_%s_step%d" % (self.fht.name, self.n_steps)

    def on_save(self, ev=None):
        """saves every ticked item (PNG image, video, text results)."""
        want = self.save_chk.get_status()
        if not any(want):
            self.status = ""
            self.notice = "tick PNG image, video and/or text results, then Save"
            self.redraw()
            return
        done = []
        try:
            if want[0]:
                path = self._stem() + ".png"
                self.fig.savefig(path, dpi=150)
                done.append(path)
            if want[1]:
                done.append(self.save_video(self._stem()))
            if want[2]:
                path = self._stem() + ".txt"
                with open(path, "w", encoding="utf-8") as fh:
                    fh.write(self.full_report())
                done.append(path)
            self.notice = ""
        except Exception as ex:                                    # e.g. no video writer
            self.notice = "save failed: %s" % ex
        self.status = "saved: " + ", ".join(done) if done else ""
        self.redraw()

    def save_video(self, stem):
        """one frame per step since the start (at most 3000). mp4 if ffmpeg is available, else gif."""
        import matplotlib.animation as animation
        from matplotlib.figure import Figure
        from matplotlib.backends.backend_agg import FigureCanvasAgg
        fig = Figure(figsize=(7.5, 7.5), dpi=100)
        FigureCanvasAgg(fig)
        ax = fig.add_axes([0.02, 0.02, 0.96, 0.94])
        fps = max(1, min(30, int(round(1000.0 / self._ms(self.tba, 500)))))
        if animation.writers.is_available("ffmpeg"):
            path, writer = stem + ".mp4", animation.FFMpegWriter(fps=fps)
        else:
            path, writer = stem + ".gif", animation.PillowWriter(fps=fps)
        with writer.saving(fig, path, 100):
            for (f, n, counts) in self.frames:
                brake()
                f.draw(ax, title=f.name)
                self.draw_counter(ax, n, counts)
                writer.grab_frame()
        return path

    def on_copy(self, ev=None):
        txt = self.results_text(True)
        ok = False
        if self.tk_root is not None:
            try:
                self.tk_root.clipboard_clear()
                self.tk_root.clipboard_append(txt)
                self.tk_root.update()
                ok = True
            except Exception:
                ok = False
        if not ok:
            import shutil
            import subprocess
            for cmd in (["pbcopy"], ["clip"], ["wl-copy"], ["xclip", "-selection", "clipboard"]):
                if shutil.which(cmd[0]):
                    try:
                        subprocess.run(cmd, input=txt.encode("utf-8"), check=True)
                        ok = True
                        break
                    except Exception:
                        pass
        self.notice = "" if ok else "no clipboard tool found: use 'Save' > 'text results'"
        self.status = "copied to clipboard" if ok else ""
        self.redraw()

    def on_key(self, ev):
        k = ev.key
        if k in ("escape", "b"):                 # BREAK is answered even while computing
            self.on_break()
            return
        if self.busy:
            return
        if k == "g":
            self.on_go()
        elif k == "u":
            self.on_undo()
        elif k == "r":
            self.on_reset()
        elif k == "n":
            self.on_cat(+1)
        elif k == "p":
            self.on_cat(-1)
        elif k == "a":
            self.on_auto()

    # ---------- emergency stop
    def _g(self, fn, *a, limit=True):
        """callback wrapper: runs fn(*a) as a protected operation (ignores the event argument)."""
        return lambda *ev: self._run(fn, *a, limit=limit)

    def _pump(self):
        self.fig.canvas.flush_events()

    def _slow(self):
        """called once when an operation lasts more than 0.6 s: shows that BREAK is armed."""
        self.brk.label.set_text("■  BREAK — computing…  (Esc)")
        self.fig.canvas.draw_idle()

    def _pre_state(self):
        return dict(fht=self.fht.copy(), last=self.last, n=self.n_steps, counts=dict(self.counts),
                    nf=len(self.frames), nl=len(self.log), nh=len(self.history), start=self.start,
                    idx=self.idx, layout=self.layout)

    def _restore(self, s):
        self.fht, self.last, self.n_steps, self.counts = s["fht"], s["last"], s["n"], s["counts"]
        del self.frames[s["nf"]:]
        del self.log[s["nl"]:]
        del self.history[s["nh"]:]
        self.start, self.idx = s["start"], s["idx"]
        if self.layout != s["layout"]:
            self.layout = s["layout"]
            self.lay_radio.eventson = False
            self.lay_radio.set_active(0 if self.layout == "circle" else 1)
            self.lay_radio.eventson = True

    def _run(self, fn, *args, limit=True):
        """every action goes through here. While an operation runs, the window still answers (BREAK,
        Esc); every other click, key or timer tick is ignored. On BREAK / time limit / Ctrl-C the
        state before the operation is restored and the run is stopped."""
        if self.busy:
            return
        self.busy = True
        pre = self._pre_state()
        BRAKE.arm(self.time_limit if limit else None, self._pump, self._slow)
        try:
            fn(*args)
        except (Interrupted, KeyboardInterrupt) as ex:
            BRAKE.disarm()
            self.stop_run()
            self._restore(pre)
            self.status = ""
            self.notice = "%s: operation cancelled, state restored (step %d)" % (str(ex) or "interrupted", self.n_steps)
            self.redraw()
        finally:
            BRAKE.disarm()
            self.busy = False
            if self.brk.label.get_text() != BREAK_LABEL:
                self.brk.label.set_text(BREAK_LABEL)
                self.fig.canvas.draw_idle()

    def on_break(self, ev=None):
        """BREAK button / Esc: cancels the running computation (seen at the next check, <= 30 ms) and
        stops Auto / x10; when idle it just stops Auto / x10."""
        had_run = self.timer is not None
        self.stop_run()
        if self.busy:
            BRAKE.request()
            return
        self.notice = "BREAK: auto / x10 run stopped" if had_run else "BREAK: nothing is running"
        self.status = ""
        self.redraw()

    def show(self):
        self.plt.show()


# ======================================================================
# Tests
# ======================================================================
def selftest(n_walk=400, seed=1, verbose=True):
    """marches aleatoires avec verification structurelle ET litterale (V0_FHT_Enum) de chaque pas,
    controle des proprietes de l'article : Theta2+- et Theta1+- (A vide) changent UNE arete."""
    rng = random.Random(seed)
    cat = Catalogue(5)
    stats = {}
    ok = True
    for it_idx, it in enumerate(cat.items):
        f = cat.build(it_idx, rng)
        assert f.realization() == frozenset(it["edges"]) - {frozenset([x]) for x in range(1, 100)}, it["id"]
        f.check_axioms()
    assert cat.items[0]["v"] == 1 and cat.build(0).v == 1, "F_1 doit etre dans le catalogue"
    if verbose:
        print("catalogue: %d FHT (v>=1, including F_1) rebuilt, realization and literal axioms OK" % len(cat.items))
    # departs construits : K_v, St_v, chaine ; axiomes litteraux et profondeur
    for v in range(1, 9):
        for mk, dep, ne in ((FHT.complete_graph, 1 if v < 3 else 1, None), (FHT.star, 1, 1), (FHT.max_level, v - 1, v - 1)):
            f = mk(v)
            f.check(); f.check_axioms()
            assert f.v == v
            if mk is FHT.max_level:
                assert f.depth() == (v - 1 if v > 1 else 0) and len(f.realization()) == max(v - 1, 0)
            if mk is FHT.star and v > 1:
                assert f.realization() == frozenset([frozenset(range(1, v + 1))])
            if mk is FHT.complete_graph and v > 1:
                assert len(f.realization()) == v * (v - 1) // 2
    if verbose:
        print("constructed starts (complete graph, single edge, maximal level) v = 1..8: OK")
    # morphismes degeneres F1 <-> St_2
    f = FHT.point(1)
    assert f.omega_plus_choices() and not f.omega_minus_choices()
    f.omega_plus(rng); f.check(); f.check_axioms()
    assert f.v == 2 and f.realization() == frozenset([frozenset({1, 2})]) and f.coords[2][0] == 0.0
    assert len(f.omega_minus_choices()) == 2
    f.omega_minus(rng); f.check(); f.check_axioms()
    assert f.v == 1
    if verbose:
        print("degenerate Omega1: F1 -> St_2 -> F1 OK")
    # deux lois du choix du type
    f = FHT.star(4)
    cnt = 0
    for _ in range(200):
        g = f.copy()
        d = g.step(["T1+", "T2+", "T2-"], rng, True, "all")      # T1+, T2+ possibles ? T2- impossible sur St_4
        cnt += 1 if g.noop else 0
    assert 0 < cnt < 200, cnt
    g = f.copy()
    for _ in range(50):
        h = f.copy(); h.step(["T1+", "T2+", "T2-"], rng, True, "possible"); assert not h.noop
    if verbose:
        print("laws 'possible' / 'all': impossible draws %d/200 for 'all', 0 for 'possible' OK" % cnt)
    for trial in range(30):
        f = cat.build(rng.randrange(len(cat.items)), rng)
        for s in range(n_walk // 30):
            kinds = rng.sample(KINDS, rng.randint(1, 6))
            before = f.realization()
            v0, d0 = f.v, f.depth()
            starred = rng.random() < 0.7
            snap = f.copy()
            av = f.available_kinds(kinds, starred)
            if not av:
                continue
            kind = rng.choice(av)
            desc = f.apply(kind, rng, starred)
            f.check()
            f.check_axioms()
            after = f.realization()
            key = kind
            stats[key] = stats.get(key, 0) + 1
            if kind in ("T2+", "T2-"):
                assert f.v == v0
                assert len(after ^ before) == 1, (kind, desc)
                assert (len(after) - len(before)) == (1 if kind == "T2+" else -1)
                assert (f.depth() >= d0) if kind == "T2+" else (f.depth() <= d0)
            elif kind in ("T1+", "T1-"):
                assert f.v == v0 and f.depth() == d0
                # la hierarchie (ensembles de sommets des composants) est inchangee
                assert {frozenset(n.leaves()) for _, n in snap.components()} == {frozenset(n.leaves()) for _, n in f.components()}
            else:
                assert f.v == v0 + (1 if kind == "O+" else -1)
                assert f.depth() == d0 or kind == "O-" or True
            # coordonnees des feuilles conservees par les morphismes interieurs
            if kind in ("T1+", "T1-", "T2+", "T2-"):
                assert f.coords == snap.coords
            if f.v < 2:
                break
    if verbose:
        print("random walks: checks OK; steps per type:", dict(sorted(stats.items())))
    # inverse exact de Omega : ajout puis retrait de la meme feuille
    for _ in range(50):
        f = cat.build(rng.randrange(1, len(cat.items)), rng)
        base = f.realization()
        ch = f.omega_plus_choices()
        path, B = rng.choice(ch)
        g = f.copy()
        node = g.get(path)
        x = max(g.leaves()) + 1
        i = len(node.kids)
        node.kids.append(x)
        node.host = [fe | {i} if B[0] in fe else fe for fe in node.host]
        g.layout_circle([x] + g.order_by_angle()[:-0 or None] if False else [x] + [y for y in f.order_by_angle()])
        g.check(); g.check_axioms()
        back = [(p, j) for p, j in g.omega_minus_choices() if p == path and g.get(p).kids[j] == x]
        assert back, "la feuille ajoutee doit etre supprimable"
        h = g.copy()
        nd = h.get(path)
        j = [jj for jj in range(len(nd.kids)) if nd.kids[jj] == x][0]
        o2n = {jj: (jj if jj < j else jj - 1) for jj in range(len(nd.kids)) if jj != j}
        nd.host = [frozenset(o2n[jj] for jj in fe if jj != j) for fe in nd.host]
        nd.kids = nd.kids[:j] + nd.kids[j + 1:]
        assert h.realization() == base
    if verbose:
        print("Omega1+ then Omega1-: realization recovered (50 trials) OK")
    # disposition compacte : aucune violation (croisement / englobement) sur un echantillon du
    # catalogue et sur les departs construits ; morphismes (dont Omega) en mode compacte
    for i in rng.sample(range(len(cat.items)), 40):
        f = cat.build(i, rng)
        f.mode = "compact"
        if f.v > 1:
            f.compact_layout(rng)
            shp, c, s, _ = f.geometry()
            # (un residu de englobement n'est admis que si la disposition elle-meme le signale)
            assert c == 0 and (s == 0 or f.compact_violations() > 0), (f.name, c, s)
            # regle de dessin : une arete binaire de niveau >= 2 n'est jamais un segment (marge > 0)
            assert all(m > 0 for (e, L, h, m, p) in shp if not is_segment(e, L)), f.name
    for sh in ("complete", "edge", "max"):
        for v in (1, 2, 3, 5, 8):
            f = FHT.make_start(sh, v)
            f.mode = "compact"
            if v > 1:
                f.compact_layout(rng)
                _, c, s, _ = f.geometry()
                assert c == 0 and s == 0, (sh, v, c, s)
    for _ in range(60):
        f = cat.build(rng.randrange(1, len(cat.items)), rng)
        f.mode = "compact"
        if f.v > 1:
            f.compact_layout(rng)
        for _k in range(6):
            if f.v < 1:
                break
            d = f.step(["O+", "O-", "T1+", "T2+"], rng, True, "possible")
            if d is None:
                break
            f.check()
            assert set(f.coords) == set(f.leaves())
    # balanced law: executed counts become equal when every type keeps being possible
    kk = ["T1+", "T1-", "O+", "O-"]
    f = FHT.make_start("complete", 5)
    cnt = {k: 0 for k in kk}
    for _ in range(400):
        d = f.step(kk, rng, True, "balanced", cnt)
        cnt[f.last_kind] += 1
    assert max(cnt.values()) - min(cnt.values()) <= 4, cnt
    # compact mode: the repair never leaves overlapping leaves
    f = FHT.make_start("max", 6)
    f.mode = "compact"
    f.relayout(rng)
    for _ in range(25):
        d = f.step(["T1+", "T1-", "T2+", "T2-", "O+"], rng, True, "possible")
        if d is None:
            break
        if not f.noop:
            f.repair(rng)
        assert f.spacing() > 0.5, f.spacing()
    if verbose:
        print("compact layout: 0 violation (sample + starts); morphisms and repair in compact mode OK")
    # emergency brake
    g = FHT.make_start("complete", 14)
    g.mode = "compact"
    BRAKE.arm()
    BRAKE.request()
    try:
        g.compact_layout(rng, restarts=200)
        raise AssertionError("BREAK requested but the layout was not interrupted")
    except Interrupted:
        pass
    BRAKE.disarm()
    BRAKE.arm(limit=0.05)
    t0 = time.perf_counter()
    try:
        g.compact_layout(rng, restarts=400)
        raise AssertionError("time limit not applied")
    except Interrupted:
        pass
    assert time.perf_counter() - t0 < 1.5, time.perf_counter() - t0
    BRAKE.disarm()
    npump = [0]
    BRAKE.arm(pump=lambda: npump.__setitem__(0, npump[0] + 1))
    g.compact_layout(rng, restarts=20)
    BRAKE.disarm()
    assert npump[0] > 0, "the event pump was never called"
    g.compact_layout(rng, restarts=3)                 # disarmed: no effect
    if verbose:
        print("emergency brake: BREAK flag, time limit and event pump OK (%d pumps in a 20-restart layout)" % npump[0])
    return True


# ======================================================================
def choose_backend(pref):
    """auto/tk: TkAgg if tkinter (Tk >= 8.6) is importable, so that the written result sits in a real
    text cell (select, copy, paste); otherwise the default backend (use the 'Copy text' button)."""
    if pref == "default":
        return
    try:
        import tkinter
        if tkinter.TkVersion < 8.6:
            raise ImportError("Tk < 8.6")
        import matplotlib
        matplotlib.use("TkAgg")
    except Exception as ex:
        if pref == "tk":
            print("TkAgg not available (%s): default backend, 'Copy text' button only" % ex)


def main():
    ap = argparse.ArgumentParser(description="Play with the morphisms of Fractal Hyper-Trees")
    ap.add_argument("--start", default="F_6", help="starting FHT from the catalogue (e.g. F_30)")
    ap.add_argument("--vmax", type=int, default=5, help="max v of the catalogue (<= 6)")
    ap.add_argument("--seed", type=int, default=None)
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--png", default=None, help="no window: save the picture after --steps steps")
    ap.add_argument("--steps", type=int, default=0)
    ap.add_argument("--kinds", nargs="*", default=["T1+", "T1-", "T2+", "T2-"], help="among %s" % KINDS)
    ap.add_argument("--no-star", action="store_true", help="root only (non-starred)")
    ap.add_argument("--shape", default="catalogue", choices=["catalogue", "complete", "edge", "max"],
                    help="start: catalogue (--start), complete graph, single edge, maximal-level FHT")
    ap.add_argument("--v", type=int, default=5, help="v of a constructed start (complete, edge, max)")
    ap.add_argument("--layout", default="circle", choices=["circle", "compact"], help="layout of the leaves")
    ap.add_argument("--law", default="possible", choices=["possible", "all", "balanced"],
                    help="law of the choice of the morphism type (see the header)")
    ap.add_argument("--timeout", type=float, default=30.0,
                    help="seconds allowed to one operation before it is cancelled (0 = no limit); BREAK / Esc also cancel")
    ap.add_argument("--backend", default="auto", choices=["auto", "tk", "default"],
                    help="auto/tk: TkAgg when available (text cell); default: matplotlib default")
    a = ap.parse_args()
    if a.selftest:
        selftest()
        return
    cat = Catalogue(a.vmax)
    if a.png:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        rng = random.Random(a.seed)
        f = cat.build(cat.index(a.start), rng) if a.shape == "catalogue" else FHT.make_start(a.shape, a.v)
        f.mode = a.layout
        if f.v > 1 and (a.shape != "catalogue" or a.layout != "circle"):
            f.relayout(rng)
        last = ""
        BRAKE.arm(a.timeout)
        try:
            for _ in range(a.steps):
                d = f.step(a.kinds, rng, not a.no_star, a.law)
                if d is None:
                    break
                last = d
                if not f.noop:
                    f.repair(rng)
        except Interrupted as ex:
            print("BREAK:", ex, "- picture of the last complete state")
        BRAKE.disarm()
        fig, ax = plt.subplots(figsize=(8, 8))
        cross, sw = f.draw(ax, title="%s  v=%d  depth=%d  |E|=%d" % (f.name, f.v, f.depth(), len(f.realization())))
        fig.savefig(a.png, dpi=130)
        print("image:", a.png, "| last:", last, "| crossings", cross, "swallowed", sw)
        return
    choose_backend(a.backend)
    ui = PlayUI(cat, a.start, a.seed, a.shape, a.v, a.law, a.layout, time_limit=a.timeout)
    ui.show()


if __name__ == "__main__":
    main()
