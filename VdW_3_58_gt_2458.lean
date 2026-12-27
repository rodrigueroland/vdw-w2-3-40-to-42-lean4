/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 58) > 2458` (`w(2; 3, 58) >= 2459`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_58_2458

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

def red : Nat := 0x10200000040040000000002800100000000008001000002040002000000000100000080001104000000c000000800000200002000000401010008000010000000004000040120800000000400000012000000000000140000000004880008000000022009100000000050020000000c00400000000000a000000000100000000020410000280000000040000200000010800000104400000000000204000000000200100008000102000800000000006801001000000080000010000000400082000a00000020040010000000000000120100000000000580200040090000000000004000208120000000020002000000000041000080020001100000008000000800000000040410000008400000008002200400000800080100800000000010200000000002000000000004000000

def blue : Nat := (2 ^ 2458 - 1) ^^^ red

theorem no_red_3ap : clear 2458 3 red = true := by
  decide +kernel

theorem no_blue_58ap : clear 2458 58 blue = true := by
  decide +kernel

theorem vdw_w2_3_58_gt_2458_cert :
    clear 2458 3 red = true ∧ clear 2458 58 blue = true :=
  ⟨no_red_3ap, no_blue_58ap⟩

end VdWCert_58_2458
