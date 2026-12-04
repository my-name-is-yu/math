import Wrap.Defs

noncomputable section
namespace PermanentMod.Prefix
open Turing Function
variable {K L S : Type} {G : K→Type}

def translate : TM2.Stmt G L S → TM2.Stmt G (Option L) S
  | .push k f q => .push k f (translate q)
  | .peek k f q => .peek k f (translate q)
  | .pop k f q => .pop k f (translate q)
  | .load f q => .load f (translate q)
  | .branch f p q => .branch f (translate p) (translate q)
  | .goto f => .goto (some ∘ f)
  | .halt => .halt

def image (c : TM2.Cfg G L S) : TM2.Cfg G (Option L) S := ⟨c.l.map some,c.var,c.stk⟩
theorem translated [DecidableEq K] (p : TM2.Stmt G L S) (s : S) (st : ∀ k,List (G k)) :
    TM2.stepAux (translate p) s st=image (TM2.stepAux p s st) := by
  induction p generalizing s st with
  | branch f a b ha hb => cases h : f s <;> simp [translate,TM2.stepAux,h,ha,hb]
  | _ => simp_all [translate,TM2.stepAux,image,Function.comp_def]

def pushPrefix (k : K) (w : List (G k)) (p : TM2.Stmt G L S) : TM2.Stmt G L S :=
  w.foldl (fun tail t => .push k (fun _ => t) tail) p

theorem pushed [DecidableEq K] (k : K) (w : List (G k)) (p : TM2.Stmt G L S)
    (s : S) (st : ∀ k,List (G k)) :
    TM2.stepAux (pushPrefix k w p) s st = TM2.stepAux p s (Function.update st k (w++st k)) := by
  induction w generalizing p st with
  | nil => simp [pushPrefix]
  | cons b w ih =>
    rw [pushPrefix,List.foldl_cons]
    change TM2.stepAux (pushPrefix k w _) s st=_
    rw [ih]; simp [TM2.stepAux,Function.update_idem]

def machine (M : TM2ComputableAux Bool Bool) (w : List Bool) : TM2ComputableAux Bool Bool where
  tm := { M.tm with
    Λ := Option M.tm.Λ
    main := none
    ΛFin := by letI := M.tm.ΛFin; infer_instance
    m := fun l => l.elim (pushPrefix M.tm.k₀ (w.map M.inputAlphabet.invFun) (.goto (fun _ => some M.tm.main)))
      (fun q => translate (M.tm.m q)) }
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

theorem follows (M : TM2ComputableAux Bool Bool) (w : List Bool) (c : M.tm.Cfg) :
    (machine M w).tm.step (image c) = (M.tm.step c).map image := by
  obtain ⟨l,v,st⟩ := c
  cases l with
  | none => rfl
  | some l => exact congrArg some (translated (M.tm.m l) v st)

set_option backward.isDefEq.respectTransparency false in
theorem first (M : TM2ComputableAux Bool Bool) (w x : List Bool) :
    (machine M w).tm.step (initList (machine M w).tm (x.map M.inputAlphabet.invFun)) =
    some (image (initList M.tm ((w++x).map M.inputAlphabet.invFun))) := by
  change some (TM2.stepAux (pushPrefix _ _ _) M.tm.initialState _) = _
  set_option backward.isDefEq.respectTransparency false in
  rw [pushed]
  congr 1
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  by_cases eq : k=M.tm.k₀
  · subst k; simp [initList,Function.update_self,List.map_append,machine]
  · simp [initList,eq,machine]

set_option backward.isDefEq.respectTransparency false in
/-- Hardwiring a parameter-only prefix changes only the finite program. In
TM2 a fixed sequence of pushes can precede its first goto in one statement. -/
theorem specialize (M : TM2ComputableAux Bool Bool) (w x y : List Bool) {t : ℕ}
    (h : Wrap.Outputs M (w++x) y t) : Wrap.Outputs (machine M w) x y (t+1) := by
  obtain ⟨run⟩ := h
  have iter (j : ℕ) (c : Option M.tm.Cfg) :
      (flip Option.bind (machine M w).tm.step)^[j] (c.map image) =
      ((flip Option.bind M.tm.step)^[j] c).map image := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      cases e : (flip Option.bind M.tm.step)^[j] c with
      | none => rfl
      | some c => exact follows M w c
  refine ⟨⟨⟨run.steps+1,?_⟩,Nat.succ_le_succ run.steps_le_m⟩⟩
  rw [Function.iterate_succ_apply]
  change (flip Option.bind (machine M w).tm.step)^[run.steps] ((machine M w).tm.step (initList (machine M w).tm (x.map M.inputAlphabet.invFun))) = _
  rw [first]
  change (flip Option.bind (machine M w).tm.step)^[run.steps] ((some _).map image) = _
  rw [iter]
  exact congrArg (Option.map image) run.evals_in_steps

end PermanentMod.Prefix
