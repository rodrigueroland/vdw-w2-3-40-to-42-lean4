/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 40) > 1456` (`w(2; 3, 40) >= 1457`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_40_1456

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

def red : Nat := 0x800000002000200100000400108000000822000102000000001a0000001040820000040042000004241000000100400405008000204000100001000880020810080000800040028000000004002200000000108000000002000000051000024028000200000000409080400082001100101000100000200000000400800000684000000200010000001108004000022002048011000010000000002100c00100008000000001000000008c0002000000001000000

def blue : Nat := (2 ^ 1456 - 1) ^^^ red

theorem no_red_3ap : clear 1456 3 red = true := by
  decide +kernel

theorem no_blue_40ap : clear 1456 40 blue = true := by
  decide +kernel

theorem vdw_w2_3_40_gt_1456_cert :
    clear 1456 3 red = true ∧ clear 1456 40 blue = true :=
  ⟨no_red_3ap, no_blue_40ap⟩

end VdWCert_40_1456
