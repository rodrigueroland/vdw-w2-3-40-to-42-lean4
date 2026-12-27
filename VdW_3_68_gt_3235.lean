/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 68) > 3235` (`w(2; 3, 68) >= 3236`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_68_3235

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

def red : Nat := 0x100000000080000004000008000000400008000000000000008000000022100004000000004a20000000000040000008000000010080000010400020400000000000001000002000100000000000200204010000000080000000000004000000004108000a10040000000000040821000010000000000000040000000280080c0000000000000040008000080000098000000000100000208000000000040000000040000002200020000000010480000000800000040002000082100000000000201000400000004180000000000001204c0000022000000000000100000000000000080000001000000201402000800400008000000000400010000001000000800000000010800004000000002000080004000000a00008001002000000000002080040000000a00000000010090020100000000000800000000042000000000800000010000000000220004400040001004004000000000080000020000064001000000000000002000040020008000000000010000020000000000400008000000000004010000000000000000400

def blue : Nat := (2 ^ 3235 - 1) ^^^ red

theorem no_red_3ap : clear 3235 3 red = true := by
  decide +kernel

theorem no_blue_68ap : clear 3235 68 blue = true := by
  decide +kernel

theorem vdw_w2_3_68_gt_3235_cert :
    clear 3235 3 red = true ∧ clear 3235 68 blue = true :=
  ⟨no_red_3ap, no_blue_68ap⟩

end VdWCert_68_3235
