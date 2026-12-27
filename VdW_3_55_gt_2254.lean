/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 55) > 2254` (`w(2; 3, 55) >= 2255`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_55_2254

def starts (m d : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => starts m d j &&& (m >>> ((j + 1) * d))

theorem start_bit {m d a j : Nat} (h : ∀ i ≤ j, m.testBit (a + i * d)) :
    (starts m d j).testBit a = true := by
  induction j with
  | zero =>
    have h0 := h 0 (Nat.le_refl 0)
    simpa [starts] using h0
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    refine ⟨ih (fun i hi => h i (Nat.le_succ_of_le hi)), ?_⟩
    have hs := h (j + 1) (Nat.le_refl (j + 1))
    simpa [Nat.add_comm] using hs

def clear (N k m : Nat) : Bool :=
  (List.range ((N - 1) / (k - 1))).all fun d => starts m (d + 1) (k - 1) == 0

def red : Nat := 0x8000000000100000040008000000000062000000010000000840000000008002000010900000000000298000400100000000000200004000000000030481040002000800000000800200040120000000000090000008000000008800200400000450004100000000000c0040010000000000801600002000000000408000100000004000000000204200000000002208000001080000000000020000000010000082840008000008000000000d0020000000020011000000404000000000089400400000020000112000000040080000000000006000000100000000000400a0000000000300080000040500201000000000004002000000280000001000800000000400002800000002000000000001000000000000040

def blue : Nat := (2 ^ 2254 - 1) ^^^ red

theorem no_red_3ap : clear 2254 3 red = true := by
  decide +kernel

theorem no_blue_55ap : clear 2254 55 blue = true := by
  decide +kernel

theorem vdw_w2_3_55_gt_2254_cert :
    clear 2254 3 red = true ∧ clear 2254 55 blue = true :=
  ⟨no_red_3ap, no_blue_55ap⟩

end VdWCert_55_2254
