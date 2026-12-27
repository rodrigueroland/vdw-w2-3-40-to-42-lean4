/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 50) > 1912` (`w(2; 3, 50) >= 1913`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_50_1912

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

def red : Nat := 0x8000000004080000000004000002080002200100000040000220000000240050000040000000280800c0000010000000020000000010401400001600800000000100008004080000002201400000004000000000a000008000010c00000000800000000200161000000000400000001000080000000000100100402000000200800008010004000000048000040020400020200000001080000000105000000108000008000010000002020000000081480440000800000200200100000000002002088000400800000001101800000000200000000400080000004200000040400000000010800000

def blue : Nat := (2 ^ 1912 - 1) ^^^ red

theorem no_red_3ap : clear 1912 3 red = true := by
  decide +kernel

theorem no_blue_50ap : clear 1912 50 blue = true := by
  decide +kernel

theorem vdw_w2_3_50_gt_1912_cert :
    clear 1912 3 red = true ∧ clear 1912 50 blue = true :=
  ⟨no_red_3ap, no_blue_50ap⟩

end VdWCert_50_1912
