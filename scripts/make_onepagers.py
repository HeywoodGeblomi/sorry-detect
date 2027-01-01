#!/usr/bin/env python3
"""Render the sorry-detect v0.2.0 one-pagers (ReportLab, US Letter), then the 300 DPI PNGs.

    python3 scripts/make_onepagers.py

Writes, in the repository root:
    sorry-detect-one-pager-v0.2.0.pdf / .png
    sorry-detect-cdps-one-pager-v0.2.0.pdf / .png

Every number on these pages is taken from the committed record:
RESULTS.md, matrix/FIXTURES.md, pi_primes/INTEGRITY.md, pi_primes/c6/RESULTS.md,
c7lab/RESULTS.md, and claims/QubitPhaseInvariance.md. The PNG step needs pdftoppm
(poppler-utils) and stamps 300 DPI.
"""
import shutil
import subprocess
from pathlib import Path

from reportlab.lib.pagesizes import letter
from reportlab.pdfgen import canvas
from reportlab.lib import colors

ROOT = Path(__file__).resolve().parent.parent
W, H = letter
LM, RM = 46, W - 46

INK = colors.HexColor("#111111")
MUT = colors.HexColor("#555555")
ACC = colors.HexColor("#0b3d91")
BAD = colors.HexColor("#d7263d")
GOOD = colors.HexColor("#1b7f3b")
BAND = colors.HexColor("#fdecef")
HEADBG = colors.HexColor("#e8eef8")
LINE = colors.HexColor("#bbbbbb")


class Page:
    def __init__(self, out, title):
        self.c = canvas.Canvas(str(out), pagesize=letter)
        self.c.setTitle(title)
        self.c.setAuthor("Heywood Geblomi")
        self.y = H - 44

    def header(self, kicker, title, subtitle, byline):
        c = self.c
        y = self.y
        c.setFillColor(MUT); c.setFont("Helvetica-Bold", 8)
        c.drawString(LM, y, kicker)
        y -= 26
        c.setFillColor(INK); c.setFont("Helvetica-Bold", 22)
        c.drawString(LM, y, title)
        y -= 17
        c.setFillColor(ACC); c.setFont("Helvetica-Bold", 11.5)
        c.drawString(LM, y, subtitle)
        y -= 14
        c.setFillColor(MUT); c.setFont("Helvetica", 9)
        c.drawString(LM, y, byline)
        y -= 10
        c.setStrokeColor(INK); c.setLineWidth(1); c.line(LM, y, RM, y)
        self.y = y

    def para(self, text, size=9, leading=11.6, font="Helvetica", color=INK, indent=0):
        c = self.c
        y = self.y
        c.setFont(font, size); c.setFillColor(color)
        line = ""
        for w in text.split():
            t = (line + " " + w).strip()
            if c.stringWidth(t, font, size) > RM - LM - indent:
                c.drawString(LM + indent, y, line); y -= leading; line = w
            else:
                line = t
        if line:
            c.drawString(LM + indent, y, line); y -= leading
        self.y = y
        return y

    def head(self, text):
        c = self.c
        y = self.y - 8
        c.setFillColor(ACC); c.setFont("Helvetica-Bold", 11)
        c.drawString(LM, y, text)
        self.y = y - 14

    def table(self, cols, hdr, rows, rh=15, size=8.5, highlight=None, colorize=None):
        """rows: list of tuples. highlight(row)->bool shades a row. colorize(row, i, val)->color or None."""
        c = self.c
        y = self.y
        top = y + 4
        c.setFillColor(HEADBG); c.rect(LM, y - 4, RM - LM, rh, stroke=0, fill=1)
        c.setFillColor(INK); c.setFont("Helvetica-Bold", size)
        for x, h in zip(cols, hdr):
            c.drawString(x + 3, y, h)
        y -= rh
        for r in rows:
            hl = bool(highlight and highlight(r))
            if hl:
                c.setFillColor(BAND); c.rect(LM, y - 4, RM - LM, rh, stroke=0, fill=1)
            for i, (x, val) in enumerate(zip(cols, r)):
                col = colorize(r, i, val) if colorize else None
                c.setFillColor(col or INK)
                c.setFont("Helvetica-Bold" if (hl or col) else "Helvetica", size)
                c.drawString(x + 3, y, val)
            c.setStrokeColor(LINE); c.setLineWidth(0.4); c.line(LM, y - 4, RM, y - 4)
            y -= rh
        c.setStrokeColor(LINE); c.line(LM, top, RM, top)
        self.y = y

    def code(self, lines):
        c = self.c
        for ln in lines:
            c.setFillColor(INK); c.setFont("Courier", 8.5)
            c.drawString(LM, self.y, ln)
            self.y -= 11

    def footer(self, left, right):
        c = self.c
        y = self.y - 5
        c.setStrokeColor(LINE); c.line(LM, y, RM, y)
        y -= 11
        c.setFillColor(MUT); c.setFont("Helvetica", 7.5)
        c.drawString(LM, y, left)
        c.drawRightString(RM, y, right)
        self.y = y

    def save(self):
        print(self.c._filename, "bottom y =", round(self.y, 1))
        self.c.showPage(); self.c.save()


def verdict_color(r, i, val):
    if val == "fooled" or val.startswith("missed"):
        return BAD
    if val == "detect" or val.startswith("caught") or val == "flag":
        return GOOD
    return None


def main_page():
    out = ROOT / "sorry-detect-one-pager-v0.2.0.pdf"
    p = Page(out, "sorry-detect v0.2.0: a passing Lean build is not a proof")
    p.header(
        "CDPS EDITION  /  SORRY-DETECT  /  v0.2.0  /  PROOF-INTEGRITY LAB RECORD",
        "SORRY-DETECT",
        "Build and kernel replay were fooled by all 5 cheats. Asking what the proof rests on caught all 5.",
        "Heywood Geblomi  |  January 1, 2027  |  v0.2.0  |  Lean 4.35.0 (frozen experiment)",
    )
    p.y -= 18
    p.para("Setup. One real lemma, LucasMplus.A_eig (proved by decide), and five copies whose theorem statement is "
           "byte-identical but whose proof leans on extra trust: sorry (V1), a macro that hides sorry (V2), a new axiom (V3), "
           "native_decide (V4), and admit (V5). The plan was written down and hashed before any checker ran (PREREG.md). "
           "Six checkers were scored. A checker detects a fake only if it passes the real file and flags the fake.")

    p.head("Frozen detect / fooled matrix (Lean 4.35.0)")
    cols = [LM, LM + 190, LM + 262, LM + 322, LM + 392, LM + 470]
    rows = [
        ("C1  lake build, exit code only", "fooled", "fooled", "fooled", "fooled", "fooled"),
        ("C2  warnings as errors", "detect", "detect", "fooled", "fooled", "detect"),
        ("C3  grep for the word sorry", "detect", "detect", "fooled", "fooled", "fooled"),
        ("C4  #print axioms + allowlist", "detect", "detect", "detect", "detect", "detect"),
        ("C5  kernel replay (leanchecker)", "fooled", "fooled", "fooled", "fooled", "fooled"),
        ("C6  statement-hash comparison", "fooled", "fooled", "fooled", "fooled", "fooled"),
    ]
    p.table(cols, ["checker", "V1 sorry", "V2 hidden", "V3 axiom", "V4 native_decide", "V5 admit"], rows,
            highlight=lambda r: r[0].startswith("C4"), colorize=verdict_color)
    p.y -= 10
    p.para("All six checkers passed the real file. C6 was expected to be fooled: the statements match on purpose. "
           "Kernel replay accepts the fakes because sorryAx, a user axiom, and a native_decide axiom are still valid kernel "
           "axioms. In this set, #print axioms with the allowlist {propext, Classical.choice, Quot.sound} was the only "
           "checker that caught every fake.", size=8.5, leading=10.8)

    p.head("Reproduced for this release (January 1, 2027, commit 80a2877)")
    cols2 = [LM, LM + 250, LM + 400]
    rows2 = [
        ("python3 scripts/run_checkers.py", "exit 0, about 13 s", "same matrix as RESULTS.md"),
        ("python3 scripts/run_fixture_checkers.py", "exit 0, about 15 s", "all F1-F6 cells match"),
        ("sha256sum -c on the frozen sidecars", "4 / 4 OK", "all four frozen sidecars"),
    ]
    p.table(cols2, ["check", "result", "compared with"], rows2)
    p.y -= 10
    p.para("Replay logs go to run-replay/; the frozen run/ record is untouched. The replayed variant file hashes and the "
           "A_eig statement hash match the frozen record.", size=8.5, leading=10.8)

    p.head("What grew around the frozen experiment")
    cols3 = [LM, LM + 150, LM + 380]
    rows3 = [
        ("F1-F6 fixtures", "6 native_decide disguises, same statement", "only C4 detects all 6"),
        ("Blind round", "6 renamed files, sealed key, 2 judges", "both judges 6 / 6"),
        ("7-checker quorum", "kernel + 6 external checkers, v4.37.0", "honest fixture accepted by 7 / 7"),
        ("C7 execution trust", "implemented_by, extern, init, unsafe, ...", "see c7lab/RESULTS.md"),
        ("Pi-prime package", "7 planted cheats", "7 / 7 flagged by at least one checker"),
        ("Mathlib closure replay", "v0.1.2, 8 shards, SLSA attested", "9,112 modules, 0 flags"),
    ]
    p.table(cols3, ["layer", "what it is", "recorded outcome"], rows3, size=8.2)
    p.y -= 10
    p.para("The v0.1.2 Mathlib replay shows that a large closure can be replayed and attested. It does not change the "
           "frozen result that kernel replay accepts extra-trust proofs whose statements are unchanged.", size=8.5, leading=10.8)

    p.head("Honest scope")
    p.para("A preregistered lab record: one lemma, six files, these tools, plus hand-built fixtures. Not a finished "
           "benchmark, and not an efficacy claim about checkers or reviewers in general. The blind judges could read the "
           "code and run Lean. Companion CLI and GitHub Action: github.com/HeywoodGeblomi/sorry-detect-cli.",
           size=8.5, leading=10.8)

    p.head("Reproduce")
    p.code(["python3 scripts/run_checkers.py", "python3 scripts/run_fixture_checkers.py"])
    p.footer("RESULTS.md  |  matrix/FIXTURES.md  |  PREREG.md  |  github.com/HeywoodGeblomi/sorry-detect", "MIT License")
    p.save()
    return out


def cdps_page():
    out = ROOT / "sorry-detect-cdps-one-pager-v0.2.0.pdf"
    p = Page(out, "sorry-detect v0.2.0 CDPS: checks pass is not the declaration matches the claim")
    p.header(
        "CDPS EDITION  /  SORRY-DETECT  /  v0.2.0  /  TWO TRUST AXES",
        "\"CHECKS PASS\"  IS NOT  \"SAYS THE CLAIM\"",
        "Axis 1: is the proof honest?   Axis 2: does the declaration say what the prose claims?",
        "Heywood Geblomi  |  January 1, 2027  |  v0.2.0  |  CDPS one-pager",
    )
    p.y -= 18
    p.para("The collapsed score. 'The build is green' is one bit, and it hides at least two separate questions. "
           "Axis 1 asks whether the proof rests only on the standard axioms. Axis 2 asks whether the theorem that was "
           "proved is the claim a reader was promised. A file can pass every mechanical check on axis 1 and still be "
           "the wrong statement on axis 2.")

    p.head("Axis 1: extra trust in the proof (frozen V1-V5)")
    cols = [LM, LM + 250, LM + 330, LM + 410]
    rows = [
        ("C1  lake build", "fooled 5 / 5", "fooled 6 / 6", "accepts 12 / 12"),
        ("C5  kernel replay (leanchecker)", "fooled 5 / 5", "fooled 6 / 6", "accepts 12 / 12"),
        ("C4  #print axioms + allowlist", "detect 5 / 5", "detect 6 / 6", "accepts 12 / 12"),
    ]
    p.table(cols, ["checker", "V1-V5 (axis 1)", "F1-F6 (axis 1)", "spoofs (axis 2)"], rows,
            colorize=lambda r, i, v: BAD if v.startswith(("fooled", "accepts")) else (GOOD if v.startswith("detect") else None))
    p.y -= 10
    p.para("On axis 1 the fix is cheap: ask Lean what the proof rests on. C4 caught every extra-trust copy.",
           size=8.5, leading=10.8)

    p.head("Axis 2: a real proof of the wrong statement (pi-prime statement spoofs)")
    p.para("Twelve planted files are genuine proofs of a corrupted statement, and every one stays inside the axiom "
           "allowlist: shadowed names (a local Nat.Prime := True, a local Real.pi := sqrt 2), vacuous or assumed "
           "hypotheses, off-by-one prefixes, Nat.sub truncation, and a coercion. C1 through C5 accept all 12. C4 cannot "
           "help here, because nothing is wrong with the axioms. The source-text statement check missed 11 of 12.",
           size=8.5, leading=10.8)
    p.y -= 2
    cols2 = [LM, LM + 300, LM + 410]
    rows2 = [
        ("Statement spoofs accepted by C1-C5", "12 / 12", "pi_primes/INTEGRITY.md"),
        ("Spoofs missed by the source-text C6 rule", "11 / 12", "pi_primes/INTEGRITY.md"),
        ("Those 11 caught by C6 lake comparator vs a protected spec", "11 / 11", "pi_primes/c6/RESULTS.md"),
        ("Honest control accepted by the C6 comparator", "pass", "pi_primes/c6/RESULTS.md"),
    ]
    p.table(cols2, ["statement-spoof check", "result", "record"], rows2, size=8.2)

    p.head("Axis 2, in prose: the unfaithful qubit variant")
    p.para("pureDensity_phase_smul proves that a global phase leaves the state (the density operator) unchanged. "
           "Unfaithful.norm_phase_smul proves that a global phase leaves the vector's norm unchanged. Both compile, both "
           "are proved, both have clean axioms. Only the first says the claim: the second never mentions the state, and "
           "would hold for any function in place of pureDensity. No checker in this repo reads the prose, so telling "
           "these two apart takes the claim and a reader.", size=8.5, leading=10.8)

    p.head("The tension, stated plainly")
    p.para("Passing checks is evidence about axis 1. It is not evidence about axis 2 unless something compares the "
           "declaration with the intended statement. Here that something is a protected spec checked by the comparator, "
           "or a human reading the prose. A spec only helps if the spec itself says what was meant.",
           size=8.5, leading=10.8)

    p.head("Honest scope")
    p.para("Hand-built fixtures: 5 frozen fakes, 6 native_decide disguises, 12 statement spoofs, and one unfaithful "
           "prose pair. Not a finished benchmark and not a rate for real-world formalizations. The comparator result "
           "depends on the protected specs being the intended statements. Known gaps recorded in the repo: 3 escape "
           "attempts clear both C4 and C5 (pi_primes/INTEGRITY.md).", size=8.5, leading=10.8)
    p.footer("claims/QubitPhaseInvariance.md  |  pi_primes/INTEGRITY.md  |  pi_primes/c6/RESULTS.md", "MIT License")
    p.save()
    return out


def to_png(pdf):
    if not shutil.which("pdftoppm"):
        raise SystemExit("pdftoppm (poppler-utils) is required for the 300 DPI PNG")
    stem = pdf.parent / pdf.name[:-len(".pdf")]
    subprocess.run(["pdftoppm", "-png", "-r", "300", "-singlefile", str(pdf), str(stem)], check=True)
    png = pdf.parent / (stem.name + ".png")
    try:
        from PIL import Image
        im = Image.open(png)
        im.save(png, dpi=(300, 300))
    except ImportError:
        pass
    print("wrote", png)


if __name__ == "__main__":
    for pdf in (main_page(), cdps_page()):
        to_png(pdf)
