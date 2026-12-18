#!/usr/bin/env python3
"""
Targeted Adversarial Corruption Suite (stdlib-only, python3 -B -O test_verify_negative.py, ZERO bare asserts!)
Verifies that verify.py REJECTS every adversarial tamper across:
  1. Duplicate JSON keys
  2. Non-zero E_IR tamper
  3. Moment / zeta / C_phi tamper
  4. Region I floor-enclosure violation
  5. Region I tiling gap
  6. Region I Bernstein sign flip
  7. Region II tot_c / C_half understatement
  8. Region III eps_III understatement
  9. Region III column-compression mismatch
  10. Region III 2D tiling gap
  11. STU Phi_m enclosure tamper
  12. JSON <-> Lean desync & Lean `sorry` / `native_decide` / `epsCut` hygiene tamper
"""
import copy
import json
import os
import shutil
import tempfile
import sys

from fractions import Fraction

RUN_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, RUN_DIR)
import verify

TEST_COUNT = 0


def expect_reject(label, fn, expected_substr=None):
    global TEST_COUNT
    try:
        fn()
    except verify.VerificationError as e:
        msg = str(e)
        if expected_substr is not None and expected_substr not in msg:
            raise RuntimeError(
                f"TAMPER REJECTED BY WRONG BRANCH for {label}: expected {expected_substr!r} in {msg!r}"
            )
        TEST_COUNT += 1
        print(f"  [REJECTED OK] {label}: {msg[:180]}")
        return
    raise RuntimeError(f"TAMPER ESCAPED DETECTION: {label}!")


def main():
    print("=" * 72)
    print("EftGrav4DStripped1Loop — Adversarial Corruption Suite (python3 -B -O)")
    print("=" * 72)

    tmp = tempfile.mkdtemp(prefix="g4_tamper_")
    try:
        frs_src = os.path.join(verify.CERT_DIR, "cert_stripped_scalar_fixedt.json")
        frs_base = verify.load_json_strict(frs_src)

        def write_and_verify_frs(mut_fn):
            obj = copy.deepcopy(frs_base)
            mut_fn(obj)
            p = os.path.join(tmp, "mut_frs.json")
            with open(p, "w") as f:
                json.dump(obj, f)
            verify.verify_frs_cert(p)

        # 1. Duplicate JSON key
        dup_path = os.path.join(tmp, "dup.json")
        with open(dup_path, "w") as f:
            f.write('{"a": 1, "a": 2}')
        expect_reject("1. Duplicate JSON key", lambda: verify.load_json_strict(dup_path), "Duplicate JSON key")

        # 2. NaN JSON constant
        nan_path = os.path.join(tmp, "nan.json")
        with open(nan_path, "w") as f:
            f.write('{"a": NaN}')
        expect_reject("2. NaN JSON constant", lambda: verify.load_json_strict(nan_path), "Forbidden JSON constant")

        # 3. Non-zero E_IR tamper
        expect_reject("3. FRS non-zero E_IR", lambda: write_and_verify_frs(lambda o: o.__setitem__("E_IR", 1)), "E_IR != 0")

        # 4. Zeta ratio tamper (claim sharper bound than g_u justifies!)
        expect_reject("4. FRS zeta_exact tamper", lambda: write_and_verify_frs(lambda o: o.__setitem__("zeta_exact", [o["zeta_exact"][0] - 1, o["zeta_exact"][1]])), "g'(0)=2*zeta failed")

        # 5. Region I floor-enclosure violation (+1 on poly[0] breaks floor enclosure!)
        def mut_r1_floor(o):
            o["reg1"]["beta0"]["0"][0]["poly"][0] += 1000000
        expect_reject("5. FRS RegI floor enclosure violation", lambda: write_and_verify_frs(mut_r1_floor), "floor enclosure violated")

        # 6. Region I tiling gap (drop last interval of a multi-interval spin so floor checks pass and tiling check fires!)
        def mut_r1_gap(o):
            # Pick a spin with >= 2 intervals and drop its last interval
            for J, ints in o["reg1"]["beta0"].items():
                if len(ints) >= 2:
                    o["reg1"]["beta0"][J] = ints[:-1]
                    return
            o["reg1"]["beta0"]["0"][0]["b"] = [1, 20]
        expect_reject("6. FRS RegI tiling gap (dropped last interval)", lambda: write_and_verify_frs(mut_r1_gap), "tiling ends at")

        # 7. Region I Bernstein sign flip
        def mut_r1_sign(o):
            o["reg1"]["beta0"]["0"][0]["poly"] = [-abs(v) - 1 for v in o["reg1"]["beta0"]["0"][0]["poly"]]
        expect_reject("7. FRS RegI Bernstein positivity fail", lambda: write_and_verify_frs(mut_r1_sign), "1D scaled Bernstein FAILED")

        # 8. Region II tot_c understatement
        def mut_r2_totc(o):
            o["reg2"]["beta0"]["tot_c"] = [1, 1000]
        expect_reject("8. FRS RegII tot_c understatement", lambda: write_and_verify_frs(mut_r2_totc), "tot_c understated")

        # 9. Region III eps_III understatement
        def mut_r3_eps(o):
            o["reg3"]["beta0"]["eps_III"] = [0, 1]
        expect_reject("9. FRS RegIII eps_III understatement", lambda: write_and_verify_frs(mut_r3_eps), "eps_III understated")

        # 10. Region III column-compression mismatch
        def mut_r3_comp(o):
            o["reg3"]["beta0"]["boxes"][0]["A_int_comp"][0][0] += 1
        expect_reject("10. FRS RegIII column-compression tamper", lambda: write_and_verify_frs(mut_r3_comp), "column compression")

        # 11. Region III 2D tiling gap
        def mut_r3_tile(o):
            o["reg3"]["beta0"]["boxes"][-1]["x1"] = [1, 1]
        expect_reject("11. FRS RegIII 2D tiling gap", lambda: write_and_verify_frs(mut_r3_tile), "bad x tiling")

        # 12. STU certificate tampers (if cert_stripped_scalar_stu.json exists)
        stu_src = os.path.join(verify.CERT_DIR, "cert_stripped_scalar_stu.json")
        if os.path.exists(stu_src):
            stu_base = verify.load_json_strict(stu_src)

            def write_and_verify_stu(mut_fn):
                obj = copy.deepcopy(stu_base)
                mut_fn(obj)
                p = os.path.join(tmp, "mut_stu.json")
                with open(p, "w") as f:
                    json.dump(obj, f)
                verify.verify_stu_cert(p)

            expect_reject("12a. STU C_phi >= 65.7 tamper", lambda: write_and_verify_stu(lambda o: o.__setitem__("C_phi_exact", [657, 10])), "C_phi >= 65.7")
            def mut_stu_enc(o):
                o["reg1"]["2"]["enclosure"]["up_intervals"][0]["poly"][0] += 10**18
            expect_reject("12b. STU Phi_m enclosure floor violation", lambda: write_and_verify_stu(mut_stu_enc), "floor enclosure violated")
            def mut_stu_xtop(o):
                l_hi = str(o["l0"] - 2)
                o["reg1"][l_hi]["x_top"] = [1, 1000]
            expect_reject("12c. STU x_top coverage gap", lambda: write_and_verify_stu(mut_stu_xtop), "x_top=")
            def mut_stu_chalf(o):
                o["reg2"]["C_half"] = [1, 1000]
            expect_reject("12d. STU RegII C_half understatement", lambda: write_and_verify_stu(mut_stu_chalf), "C_half understated")
            def mut_stu_r3eps(o):
                o["reg3"]["strips"][0]["eps_III"] = [0, 1]
            expect_reject("12e. STU RegIII strip0 eps_III understatement", lambda: write_and_verify_stu(mut_stu_r3eps), "eps_III understated")
            def mut_stu_strip_gap(o):
                o["reg3"]["strips"] = o["reg3"]["strips"][:-1]
            expect_reject("12f. STU RegIII strip tiling gap (dropped last strip)", lambda: write_and_verify_stu(mut_stu_strip_gap), "strips end at")
            def mut_stu_flat_desync(o):
                o["reg3"]["boxes"] = o["reg3"]["boxes"][:-1]
            expect_reject("12g. STU RegIII flat-boxes vs strips desync", lambda: write_and_verify_stu(mut_stu_flat_desync), "flat boxes list does not match")

        # 13. Lean hygiene & JSON<->Lean desync tampers (tested on temp copy of LEAN_DIR)
        orig_lean = verify.LEAN_DIR
        try:
            lean_copy = os.path.join(tmp, "lean_copy")
            shutil.copytree(orig_lean, lean_copy)
            verify.LEAN_DIR = lean_copy

            # 13a. Inject `sorry` into a Lean module
            p_sc = os.path.join(lean_copy, "StrippedScalarFixedT.lean")
            orig_txt = open(p_sc).read()
            open(p_sc, "w").write(orig_txt + "\ntheorem bad : True := by sorry\n")
            expect_reject("13a. Lean `sorry` injection", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "sorry")
            open(p_sc, "w").write(orig_txt)

            # 13b. Inject `native_decide` into a Lean module
            open(p_sc, "w").write(orig_txt + "\ntheorem bad : True := by native_decide\n")
            expect_reject("13b. Lean `native_decide` injection", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "native_decide")
            open(p_sc, "w").write(orig_txt)

            # 13c. Inject forbidden `epsCut` field into Stripped module
            open(p_sc, "w").write(orig_txt + "\ndef epsCut : Nat := 0\n")
            expect_reject("13c. Lean forbidden `epsCut` (E_IR) injection", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "forbidden E_IR/epsCut")
            open(p_sc, "w").write(orig_txt)

            # 13d. JSON <-> Lean zeta desync
            bad_frs = copy.deepcopy(frs_base)
            bad_frs["zeta_exact"] = [1, 1]
            expect_reject("13d. JSON <-> Lean zeta desync", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": bad_frs}), "frsScZetaExact mismatch")

            # 13e. Mutate non-zero row (row 1) of a Region III box matrix vs Lean
            bad_r3 = copy.deepcopy(frs_base)
            bad_r3["reg3"]["beta0"]["boxes"][0]["A_int_comp"][1][0] += 1
            expect_reject("13e. JSON <-> Lean Region III non-zero row desync", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": bad_r3}), "full matrix mismatch")

            # 13f. Mutate a Region I interval certificate polynomial vs Lean
            bad_r1 = copy.deepcopy(frs_base)
            bad_r1["reg1"]["beta0"]["0"][0]["poly"][0] += 1
            expect_reject("13f. JSON <-> Lean Region I interval polynomial desync", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": bad_r1}), "Region I beta0 spin J=0 mismatch")

            # 13g. Understate Region II totCUb literal in Lean
            mut_totc = orig_txt.replace("def frsScReg2_beta0_totCUb : Q := ⟨59255931, 500000⟩", "def frsScReg2_beta0_totCUb : Q := ⟨1, 1⟩")
            open(p_sc, "w", encoding="utf-8").write(mut_totc)
            expect_reject("13g. Lean Region II totCUb understatement desync", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "totCUb")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            # 14a-f. P0-1: Control-metadata pinning, empty h_list, J0 < 48, bool-as-int
            expect_reject("14a. FRS empty h_list=[] vacuous bypass", lambda: write_and_verify_frs(lambda o: o.__setitem__("h_list", [])), "h_list")

            ph_base = verify.load_json_strict(os.path.join(verify.CERT_DIR, "cert_stripped_photon_1loop.json"))
            def write_pinned(base_obj, fname, mut_fn):
                obj = copy.deepcopy(base_obj)
                mut_fn(obj)
                p = os.path.join(tmp, fname)
                with open(p, "w") as f:
                    json.dump(obj, f)
                verify.verify_frs_cert(p)

            expect_reject(
                "14b. FRS dropped helicity channel vs pinned spec",
                lambda: write_pinned(ph_base, "cert_stripped_photon_1loop.json", lambda o: o.__setitem__("h_list", [0])),
                "h_list=[0] != expected [0, 2]",
            )
            expect_reject(
                "14c. FRS wrong p_H vs pinned spec",
                lambda: write_pinned(frs_base, "cert_stripped_scalar_fixedt.json", lambda o: o.__setitem__("p_H", 1)),
                "p_H=1 != expected 3",
            )
            ph_imp = verify.load_json_strict(os.path.join(verify.CERT_DIR, "cert_stripped_photon_1loop_imp.json"))
            expect_reject(
                "14d. FRS wrong kill_u2 vs pinned spec",
                lambda: write_pinned(ph_imp, "cert_stripped_photon_1loop_imp.json", lambda o: o.__setitem__("kill_u2", False)),
                "kill_u2=False != expected True",
            )
            expect_reject(
                "14e. FRS J0 < 48 for beta=4 bump envelope",
                lambda: write_pinned(ph_base, "cert_stripped_photon_1loop.json", lambda o: o.__setitem__("J0", 40)),
                "< 48",
            )
            expect_reject(
                "14f. FRS boolean-as-int (E_IR = False) rejected",
                lambda: write_and_verify_frs(lambda o: o.__setitem__("E_IR", False)),
                "Forbidden bool",
            )

            # 14g-i. P0-1: STU n_tau=0, n_v=0, odd l0
            stu_src_p = os.path.join(verify.CERT_DIR, "cert_stripped_scalar_stu.json")
            stu_base_obj = verify.load_json_strict(stu_src_p)
            W1_stu, w0_stu = verify.exact_stu_W1([verify.parse_q(p) for p in stu_base_obj["g_u"]])
            expect_reject("14g. STU n_tau=0 vacuous RegII bypass", lambda: verify.compute_exact_stu_reg2_bounds(W1_stu, w0_stu, 0, 256), "expected >= 1")
            expect_reject("14h. STU n_v=0 vacuous RegII bypass", lambda: verify.compute_exact_stu_reg2_bounds(W1_stu, w0_stu, 64, 0), "expected >= 1")

            def write_stu_mut(mut_fn):
                obj = copy.deepcopy(stu_base_obj)
                mut_fn(obj)
                p = os.path.join(tmp, "mut_stu2.json")
                with open(p, "w") as f:
                    json.dump(obj, f)
                verify.verify_stu_cert(p)

            expect_reject("14i. STU odd l0=581 rejected", lambda: write_stu_mut(lambda o: o.__setitem__("l0", 581)), "must be even")

            # 15a-b. P0-2: Float rejection at JSON parse time AND in-memory N=2**54 compress_cols_2d exploit
            flt_path = os.path.join(tmp, "flt.json")
            with open(flt_path, "w") as f:
                f.write('{"a": 1.5}')
            expect_reject("15a. JSON float rejected by load_json_strict", lambda: verify.load_json_strict(flt_path), "Forbidden JSON float")

            N54 = 2 ** 54
            mat_54 = [[Fraction(N54 - 1), Fraction(-N54)]]
            bx_54 = [{
                "x0": [0, 1],
                "x1": [1, 1],
                "s0": [0, 1],
                "s1": [1, 1],
                "scale": 1,
                "dy_comp": 0,
                "A_int": [[N54 - 1, -float(N54)]],
                "A_int_comp": [[0]],
            }]
            expect_reject(
                "15b. Direct verify_2d_boxes N=2^54 float-rounding exploit",
                lambda: verify.verify_2d_boxes(mat_54, bx_54, Fraction(1), Fraction(1), "exploit_2p54"),
                "expected exact int, got float",
            )

            # 16a-d. P1-1 & P1-6: Linked Reg3BoxCert endpoint shift + STU Lean shard/RegII/RegIII desync
            mut_ep = orig_txt.replace("⟨⟨0, 1⟩, ⟨169, 2⟩, ⟨0, 1⟩, ⟨1, 14641⟩, 1, frsScReg3_beta0_box0⟩", "⟨⟨0, 1⟩, ⟨170, 2⟩, ⟨0, 1⟩, ⟨1, 14641⟩, 1, frsScReg3_beta0_box0⟩")
            open(p_sc, "w", encoding="utf-8").write(mut_ep)
            expect_reject("16a. Linked Reg3BoxCert endpoint shift in Lean", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "Reg3 x-domain mismatch")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            bad_stu_r1 = copy.deepcopy(stu_base_obj)
            bad_stu_r1["reg1"]["0"]["intervals"][0]["poly"][0] += 1
            expect_reject("16b. STU JSON <-> Lean RegI shard desync", lambda: verify.verify_lean_sync({"cert_stripped_scalar_stu.json": bad_stu_r1}), "STU Region I spin l=0 mismatch")

            p_stu_base = os.path.join(lean_copy, "StrippedScalarSTUBase.lean")
            orig_stu_base = open(p_stu_base, "r", encoding="utf-8").read()
            open(p_stu_base, "w", encoding="utf-8").write(orig_stu_base.replace("def scSTUReg2C32Ub : Q := ⟨365263051, 1000000⟩", "def scSTUReg2C32Ub : Q := ⟨1, 1⟩"))
            expect_reject("16c. STU Lean RegII C32Ub understatement desync", lambda: verify.verify_lean_sync({"cert_stripped_scalar_stu.json": stu_base_obj}), "scSTUReg2C32Ub")
            open(p_stu_base, "w", encoding="utf-8").write(orig_stu_base)

            bad_stu_r3 = copy.deepcopy(stu_base_obj)
            bad_stu_r3["reg3"]["boxes"][0]["A_int_comp"][2][0] += 1
            expect_reject("16d. STU JSON <-> Lean RegIII non-zero row desync", lambda: verify.verify_lean_sync({"cert_stripped_scalar_stu.json": bad_stu_r3}), "full matrix mismatch in scSTUReg3_box0")

            # 17a-l. v4 P0-1 / P0-2 / P1-5 / P2 hardening regressions
            mut_take0 = orig_txt.replace("[999999825384, 0],", "[999999825384, 0].take 0,", 1)
            if mut_take0 == orig_txt:
                raise RuntimeError("Test setup error: target row not found for 17a")
            open(p_sc, "w", encoding="utf-8").write(mut_take0)
            expect_reject("17a. Lean RegIII `.take 0` syntax spoof rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "expected ',' or ']'")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            mut_map0 = orig_txt.replace("def frsScReg3_beta0_box0 : List Poly1 := [", "def frsScReg3_beta0_box0 : List Poly1 := (List.map (fun _ => []) [", 1)
            open(p_sc, "w", encoding="utf-8").write(mut_map0)
            expect_reject("17b. Lean RegIII `.map` wrapper spoof rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "expected '['")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            # 17c. Out-of-block Region I spoof: empty real batch b0, move literal to unused decoy def
            idx_b0 = orig_txt.index("def frsScReg1_beta0_b0 : List (Nat × List frsScIntCert) := [")
            idx_b0_end = orig_txt.index("\ntheorem frsScReg1_beta0_b0_ok", idx_b0)
            b0_block = orig_txt[idx_b0:idx_b0_end]
            decoy_block = b0_block.replace("def frsScReg1_beta0_b0", "def frsScReg1_decoy_b0", 1)
            mut_oob = orig_txt[:idx_b0] + "def frsScReg1_beta0_b0 : List (Nat × List frsScIntCert) := []\n" + decoy_block + orig_txt[idx_b0_end:]
            open(p_sc, "w", encoding="utf-8").write(mut_oob)
            expect_reject("17c. Out-of-block Region I dead-code spoof rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "spin-set mismatch")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            # 17d. Lean Region II zero root lower bound `b0Pow32Lo = ⟨0, 1⟩` rejected
            mut_zero_root = orig_txt.replace("def frsScReg2_beta0_b0Pow32Lo : Q := ⟨132574, 1000⟩", "def frsScReg2_beta0_b0Pow32Lo : Q := ⟨0, 1⟩")
            open(p_sc, "w", encoding="utf-8").write(mut_zero_root)
            expect_reject("17d. Lean RegII zero b0Pow32Lo spoof rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "invalid frsScReg2_beta0_b0Pow32Lo")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            # 17e-g. Expanded Lean hygiene: `admit`, `decide +native`, `debug.skipKernelTC`, and char-literal `'"'` bypass
            open(p_sc, "w", encoding="utf-8").write(orig_txt + "\ntheorem fake_admit : True := by admit\n")
            expect_reject("17e. Lean `admit` injection rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "admit")
            open(p_sc, "w", encoding="utf-8").write(orig_txt + "\ntheorem fake_dn : True := by decide +native\n")
            expect_reject("17f. Lean `decide +native` injection rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "decide +native")
            open(p_sc, "w", encoding="utf-8").write(orig_txt + "\nset_option debug.skipKernelTC true\n")
            expect_reject("17g. Lean `debug.skipKernelTC` injection rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "debug.skipKernelTC")
            open(p_sc, "w", encoding="utf-8").write(orig_txt + "\ndef chQuote : Char := '\"'\ntheorem fake_char_sorry : True := by sorry\n")
            expect_reject("17h. Lean char-literal quote `sorry` bypass rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "sorry")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            # 17i. STU reg2.c_II overstatement tamper rejected
            expect_reject(
                "17i. STU reg2.c_II overstatement tamper rejected",
                lambda: write_stu_mut(lambda o: o["reg2"].__setitem__("c_II", [100, 1])),
                "exceeds certified floor",
            )

            # 17j. IV.__init__ float/bool/inverted-raw rejection
            expect_reject("17j. IV.__init__ float input rejected", lambda: verify.IV(1.5), "exact int or Fraction")
            expect_reject("17k. IV.__init__ bool input rejected", lambda: verify.IV(True), "exact int or Fraction")
            expect_reject("17l. IV.__init__ inverted raw interval rejected", lambda: verify.IV(10, 5, _raw=True), "Invalid raw IV")

            # 18a-f. v5 P1-3 & P1-4 regressions (GDen=0, MomLcm=0, E_IR two-space, decoy namespace, indented def, hardcoded interface numeral)
            mut_gden0 = orig_txt.replace("def frsScGDen : Nat := 12682482702389506032", "def frsScGDen : Nat := 0")
            open(p_sc, "w", encoding="utf-8").write(mut_gden0)
            expect_reject("18a. Lean GDen=0 moment-checker vacuity spoof rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "non-positive frsScGDen=0")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            mut_lcm0 = orig_txt.replace("def frsScMomLcm : Nat := 360360", "def frsScMomLcm : Nat := 0")
            open(p_sc, "w", encoding="utf-8").write(mut_lcm0)
            expect_reject("18b. Lean MomLcm=0 moment-checker vacuity spoof rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "non-positive frsScMomLcm=0")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            mut_eir2 = orig_txt.replace("  heavySum : R", "  E_IR  : R\n  heavySum : R", 1)
            open(p_sc, "w", encoding="utf-8").write(mut_eir2)
            expect_reject("18c. Lean two-space `E_IR  : R` field bypass rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "forbidden E_IR/epsCut")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            mut_decoy = orig_txt + "\nnamespace Decoy\ndef x : Nat := 0\nend Decoy\n"
            open(p_sc, "w", encoding="utf-8").write(mut_decoy)
            expect_reject("18d. Lean decoy namespace spoof rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "unexpected/decoy namespace")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            mut_ind = orig_txt.replace("def frsScJ0 : Nat := 60", "  def frsScJ0 : Nat := 60", 1)
            open(p_sc, "w", encoding="utf-8").write(mut_ind)
            expect_reject("18e. Lean indented top-level def spoof rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "indented top-level declaration")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            mut_iface = orig_txt.replace("ofNatR (R := R) frsScZetaExact.den", "ofNatR (R := R) 1", 1)
            open(p_sc, "w", encoding="utf-8").write(mut_iface)
            expect_reject("18f. Lean hardcoded CompositionalInterface numeral spoof rejected", lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}), "must derive numerals from frsScZetaExact")
            open(p_sc, "w", encoding="utf-8").write(orig_txt)

            # 19a-f. v7 regressions (FRS stored reg2 fields c_II/delta_II/max_slice, n_sub, paper, and multiline Lean interface injection)
            expect_reject(
                "19a. FRS reg2.c_II overstatement tamper rejected",
                lambda: write_and_verify_frs(lambda o: o["reg2"]["beta0"].__setitem__("c_II", [10**9, 1])),
                "reg2 c_II mismatch/overstated",
            )
            expect_reject(
                "19b. FRS reg2.delta_II overstatement tamper rejected",
                lambda: write_and_verify_frs(lambda o: o["reg2"]["beta0"].__setitem__("delta_II", [10**9, 1])),
                "reg2 delta_II mismatch",
            )
            expect_reject(
                "19c. FRS reg2.max_slice understatement tamper rejected",
                lambda: write_and_verify_frs(lambda o: o["reg2"]["beta0"].__setitem__("max_slice", [0, 1])),
                "reg2 max_slice mismatch",
            )
            expect_reject(
                "19d. FRS n_sub=50 metadata tamper rejected",
                lambda: write_and_verify_frs(lambda o: o.__setitem__("n_sub", 50)),
                "n_sub=50 inconsistent with p_H",
            )
            expect_reject(
                "19e. FRS paper='unrelated' metadata tamper rejected",
                lambda: write_and_verify_frs(lambda o: o.__setitem__("paper", "unrelated")),
                "unexpected paper='unrelated'",
            )
            mut_ml = orig_txt.replace(
                "frsScZetaExact.den",
                "(frsScZetaExact.den +\n                        1)",
            )
            if mut_ml == orig_txt:
                raise RuntimeError("Test setup error: frsScZetaExact.den not found for 19f")
            open(p_sc, "w", encoding="utf-8").write(mut_ml)
            expect_reject(
                "19f. Lean multiline `(frsScZetaExact.den +\\n 1)` interface injection rejected",
                lambda: verify.verify_lean_sync({"cert_stripped_scalar_fixedt.json": frs_base}),
                "structural mismatch",
            )
            open(p_sc, "w", encoding="utf-8").write(orig_txt)
        finally:
            verify.LEAN_DIR = orig_lean

        EXPECTED_TEST_COUNT = 64
        if TEST_COUNT != EXPECTED_TEST_COUNT:
            raise RuntimeError(f"Expected {EXPECTED_TEST_COUNT} negative tests to run, executed {TEST_COUNT}")
        print(f"\n[ADVERSARIAL CORRUPTION SUITE COMPLETED: {TEST_COUNT}/{EXPECTED_TEST_COUNT} MUTATIONS REJECTED] Every adversarial mutation was rejected cleanly.")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
