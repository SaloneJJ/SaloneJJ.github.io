# -*- coding: utf-8 -*-
"""PlayMorphisms : jouer avec les morphismes élémentaires des Fractal Hyper-Trees.

JJ SALONE, FHT 2026. Interface Streamlit au-dessus du moteur V0_FHT_PlayMorphisms.py
(classes CSH et FHT, morphismes Θ1±, Θ2±, Ω1±, diagrammes d'Euler). Le moteur n'est pas
modifié. Le catalogue des FHT à v ≤ 5 sommets (catalogue_v5.json) est celui de
V0_FHT_Enum.run_brute(5), précalculé.
"""
import json, os, random
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import streamlit as st
import V0_FHT_PlayMorphisms as P

S = st.session_state
if "lang" not in S:                                   # langue : ?lang=en dans l'adresse, sinon francais
    try:
        S.lang = "en" if str(st.query_params.get("lang", "fr")).lower().startswith("en") else "fr"
    except Exception:
        S.lang = "fr"
st.set_page_config(page_title="PlayMorphisms — Fractal Hyper-Trees", page_icon="🌳", layout="wide")

HERE = os.path.dirname(os.path.abspath(__file__))
T = {
    "fr": dict(
        titre="PlayMorphisms", sous="Les morphismes élémentaires des Fractal Hyper-Trees",
        sous2="Choisir un FHT de départ et des morphismes à gauche, puis avancer pas à pas.", bouton_langue="English",
        depart="FHT de départ", forme="Forme", cat="catalogue (v ≤ 5)", complet="graphe complet K_v",
        arete="arête unique St_v", chaine="niveau maximal (chaîne)", choix="FHT du catalogue", v="nombre de sommets v",
        morph="Morphismes tirés", etoile="agir aussi sur les descendants (versions étoilées)",
        loi="Loi du tirage", lois={"possible": "uniforme parmi les types possibles",
                                   "all": "uniforme parmi les types cochés (impossible = sans effet)",
                                   "balanced": "équilibrée (fréquences égales)"},
        dispo="Disposition", cercle="cercle", compact="compacte", graine="graine aléatoire",
        un="Un pas", dix="10 pas", annuler="Annuler", reinit="Recommencer",
        rien="Aucun des morphismes cochés n'est possible ici.", aucun="Cochez au moins un morphisme.",
        etat="État", sommets="sommets", prof="profondeur", aretes="arêtes", aut="|Aut F|", orbites="orbites",
        real="Réalisation", journal="Journal", pas="pas", depart_j="départ",
        comptes="Morphismes appliqués", retour="← Fractal Hyper-Trees", site="../",
        note="Le moteur est le code du programme FHT (Python pur + matplotlib), exécuté dans votre navigateur. "
             "Il ne vérifie pas les axiomes à chaque pas : la théorie garantit que les morphismes préservent les FHT. "
             "Définitions : article I, arXiv:2609.19895.",
        legende="Arêtes binaires de niveau 1 : segments ; autres arêtes : formes convexes ; composante à arête unique : remplie ; "
                "composante dont l'hôte est un graphe complet : hachurée. Une couleur par niveau."),
    "en": dict(
        titre="PlayMorphisms", sous="The elementary morphisms of Fractal Hyper-Trees",
        sous2="Pick a starting FHT and morphisms on the left, then step forward.", bouton_langue="Français",
        depart="Starting FHT", forme="Shape", cat="catalogue (v ≤ 5)", complet="complete graph K_v",
        arete="single edge St_v", chaine="maximal level (chain)", choix="FHT from the catalogue", v="number of vertices v",
        morph="Morphisms drawn", etoile="also act on descendants (starred versions)",
        loi="Drawing law", lois={"possible": "uniform among possible types",
                                 "all": "uniform among ticked types (impossible = no effect)",
                                 "balanced": "balanced (equal frequencies)"},
        dispo="Layout", cercle="circle", compact="compact", graine="random seed",
        un="One step", dix="10 steps", annuler="Undo", reinit="Restart",
        rien="None of the ticked morphisms is possible here.", aucun="Tick at least one morphism.",
        etat="State", sommets="vertices", prof="depth", aretes="edges", aut="|Aut F|", orbites="orbits",
        real="Realization", journal="Log", pas="step", depart_j="start",
        comptes="Morphisms applied", retour="← Fractal Hyper-Trees", site="../en/",
        note="The engine is the FHT programme's own code (pure Python + matplotlib), running in your browser. "
             "It does not check the axioms at each step: the theory guarantees that the morphisms preserve FHTs. "
             "Definitions: paper I, arXiv:2609.19895.",
        legende="Binary edges of level 1: segments; other edges: convex shapes; single-edge component: filled; "
                "component whose host is a complete graph: hatched. One colour per level."),
}
NOMS = {"fr": {"T1+": "Θ1+ fusion", "T1-": "Θ1− fission", "T2+": "Θ2+ agrégation",
               "T2-": "Θ2− explosion", "O+": "Ω1+ ajout d'une feuille", "O-": "Ω1− retrait d'une feuille"},
        "en": dict(P.KIND_NAMES)}


@st.cache_data
def catalogue():
    return json.load(open(os.path.join(HERE, "catalogue_v5.json"), encoding="utf-8"))


lang = S.lang
t = T[lang]
CAT = catalogue()

st.sidebar.markdown(f"[{t['retour']}]({t['site']})")
st.sidebar.header(t["depart"])
forme = st.sidebar.selectbox(t["forme"], ["catalogue", "complete", "edge", "max"],
                             format_func=lambda k: {"catalogue": t["cat"], "complete": t["complet"],
                                                    "edge": t["arete"], "max": t["chaine"]}[k], key="forme")
if forme == "catalogue":
    ids = [c["id"] for c in CAT]
    fid = st.sidebar.selectbox(t["choix"], ids, index=ids.index("F_30"),
                               format_func=lambda i: "%s  (v = %d, N = %d)" % (i, CAT[ids.index(i)]["v"], CAT[ids.index(i)]["N"]), key="fid")
    cle_depart = ("catalogue", fid)
else:
    v = st.sidebar.slider(t["v"], 1, 10, 5, key="v")
    cle_depart = (forme, v)

st.sidebar.header(t["morph"])
kinds = [k for k in P.KINDS if st.sidebar.checkbox(NOMS[lang][k], value=True, key="k" + k)]
etoile = st.sidebar.checkbox(t["etoile"], value=True, key="etoile")
loi = st.sidebar.radio(t["loi"], list(t["lois"]), format_func=lambda k: t["lois"][k], key="loi")
mode = st.sidebar.radio(t["dispo"], ["circle", "compact"], horizontal=True,
                        format_func=lambda k: t["cercle"] if k == "circle" else t["compact"], key="mode")
graine = st.sidebar.number_input(t["graine"], min_value=0, max_value=10**6, value=1, step=1, key="graine")


def construire(cle, mode, graine):
    rng = random.Random(graine)
    forme, x = cle
    if forme == "catalogue":
        it = CAT[[c["id"] for c in CAT].index(x)]
        f = P.FHT.point(1, it["id"]) if it["v"] == 1 else P.FHT.from_edges([set(e) for e in it["edges"]], name=it["id"])
    else:
        f = P.FHT.make_start(forme, x)
    if f.v > 1:
        f.relayout(rng)
    f.mode = mode
    if mode == "compact" and f.v > 1:
        f.compact_layout(rng)
    return f, rng


config = (cle_depart, mode, graine)
if S.get("config") != config:
    S.config = config
    S.fht, S.rng = construire(cle_depart, mode, graine)
    S.hist, S.n, S.counts = [], 0, {k: 0 for k in P.KINDS}
    S.log = [(0, t["depart_j"] + " : " + S.fht.name)]
    S.msg = ""


def un_pas():
    if not kinds:
        S.msg = t["aucun"]; return False
    avant = (S.fht.copy(), S.rng.getstate(), dict(S.counts), S.n, len(S.log))
    d = S.fht.step(kinds, S.rng, etoile, loi, S.counts)
    if d is None:
        S.msg = t["rien"]; return False
    S.hist.append(avant)
    S.n += 1
    if not S.fht.noop:
        S.counts[S.fht.last_kind] += 1
        if S.fht.mode == "compact":
            S.fht.repair(S.rng)
    S.log.append((S.n, d))
    S.msg = ""
    return True


def _basculer():
    S.lang = "en" if S.lang == "fr" else "fr"


h1, h2 = st.columns([6, 1])
with h1:
    st.markdown("<h1 style='margin-bottom:0'>%s</h1><p style='font-size:1.25rem;margin:0.1rem 0 0.2rem'>%s</p>"
                % (t["titre"], t["sous"]), unsafe_allow_html=True)
    st.caption(t["sous2"])
with h2:
    st.button("🌐 " + t["bouton_langue"], on_click=_basculer, use_container_width=True)
c1, c2, c3, c4, _ = st.columns([1, 1, 1, 1, 3])
if c1.button(t["un"], type="primary", use_container_width=True):
    un_pas()
if c2.button(t["dix"], use_container_width=True):
    for _ in range(10):
        if not un_pas():
            break
if c3.button(t["annuler"], use_container_width=True, disabled=not S.hist):
    f, st_rng, counts, n, nlog = S.hist.pop()
    S.fht, S.counts, S.n, S.log = f, counts, n, S.log[:nlog]
    S.rng.setstate(st_rng)
    S.msg = ""
if c4.button(t["reinit"], use_container_width=True):
    S.config = None
    st.rerun()
if S.msg:
    st.warning(S.msg)

F = S.fht
gauche, droite = st.columns([3, 2])
with gauche:
    fig, ax = plt.subplots(figsize=(6.4, 6.4), dpi=110)
    titre = "%s — %s %d" % (F.name, t["pas"], S.n) if S.n else F.name
    F.draw(ax, titre)
    st.pyplot(fig, use_container_width=True)
    plt.close(fig)
    st.caption(t["legende"])
with droite:
    st.subheader(t["etat"])
    r = F.realization()
    a = F.aut_info(vmax=7)
    m1, m2, m3 = st.columns(3)
    m1.metric(t["sommets"], F.v)
    m2.metric(t["prof"], F.depth())
    m3.metric(t["aretes"], len(r))
    if a:
        st.markdown(f"**{t['aut']}** = {a[0]} · **{t['orbites']}** : {a[1]}")
    st.markdown(f"**{t['real']}** : `{F.realization_str()}`")
    st.markdown(f"**{t['comptes']}** : " + " · ".join(f"{NOMS[lang][k].split()[0]} {S.counts[k]}" for k in P.KINDS))
    st.subheader(t["journal"])
    st.text("\n".join(f"{n:>3}  {d}" for n, d in S.log[-12:][::-1]))
st.divider()
st.caption(t["note"] + "  ·  JJ SALONE, FHT 2026")
