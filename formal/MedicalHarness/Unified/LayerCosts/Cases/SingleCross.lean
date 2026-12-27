import MedicalHarness.Unified.LayerCosts.ScopeCases

/-! 原律 39531、39532 要求同一个显后件，第一条与 43491 共读 51399。
    在同一保留池逐一检查显出口、共同读者、其余隐步的触发模型。 -/
namespace MedicalHarness.Unified.LayerCosts.Eleven
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open scoped Classical

def crossQ : Arm :=
  ⟨[3530,38743,51399,54772,54773],[3530,38743,51399,54773],[none,some 54772],[],[],[]⟩

def crossR : Arm :=
  ⟨[3530,38743,54772,54773,54777],[3530,38743,54773,54777],[none,some 54772],[],[],[]⟩

def crossZ : Arm :=
  ⟨[-6434,51399,59979,59980,59981,59985],[-6434,51399,59979,59981,59985],
   [none,some 59980],[[51399]],[],[]⟩

def crossD : Terms := [3530,38743,54773]
def crossArms : List Arm := [crossQ,crossR,crossZ]

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}

structure CrossBudget (rs kept : List (Clause Int B)) : Prop where
  outlet : ∃ s, ∀ t ∈ kept, ∀ arm ∈ [crossQ,crossR], Scope.Pays source rs arm.range t →
    t.gives = some (.inl 54772) → t = s
  reader : ∃ s, ∀ t ∈ kept, ∀ arm ∈ [crossQ,crossZ], Scope.Pays source rs arm.range t →
    .inl 51399 ∈ t.needs → t = s
  witness : ∀ t ∈ kept, Scope.Pays source rs crossQ.range t →
    (∃ z, t.gives = some (.inr z)) → .inl 51399 ∉ t.needs →
    ∃ v, source v ∧ sub (val crossD) v ∧ ¬v 54772 ∧ hid t (H rs v)

private def crossE : Terms := [-6434,3530,38743,54772,54773,54777,59979,59981,59985]

private structure CrossHole (p : Arm) (y : Int) : Prop where
  miss : ¬source (val p.allowed)
  ok : source (val p.model)
  back : val p.model = put (val p.allowed) y
  shape : p.gives = [none,some y] ∧ p.absent = [] ∧ p.forces = []

private theorem broken {w : Terms} {y : Int} (i : Nat)
    (hit : laws[i]? = some ⟨w,some y⟩) (miss : y ∉ w) : ¬source (val w) := by
  intro ok
  obtain ⟨a,g,h⟩ := ok.2 _ (List.mem_of_getElem? hit) (fun _ m => m)
  exact miss (Option.some.inj g ▸ h)

private theorem qHole : CrossHole crossQ 54772 := by
  refine ⟨broken (y:=54772) 422 rfl (by decide),model_ok (by decide +kernel),?_,by decide⟩
  funext x
  simp [val,crossQ,put,or_left_comm,or_comm]

private theorem rHole : CrossHole crossR 54772 := by
  refine ⟨broken (y:=54772) 423 rfl (by decide),model_ok (by decide +kernel),?_,by decide⟩
  funext x
  simp [val,crossR,put,or_left_comm,or_comm]

private theorem zHole : CrossHole crossZ 59980 := by
  refine ⟨broken (y:=59980) 480 rfl (by decide),model_ok (by decide +kernel),?_,by decide⟩
  funext x
  simp [val,crossZ,put,or_left_comm,or_comm]

variable {p : Arm} {y : Int}

private theorem CrossHole.fix (h : CrossHole p y) : source (put (val p.allowed) y) :=
  h.back ▸ h.ok

private theorem CrossHole.legal (h : CrossHole p y) : Replay.consistent (val p.allowed) :=
  fun x on off => h.fix.1 x (.inl on) (.inl off)

private theorem CrossHole.charge (h : CrossHole p y) {t : Clause Int B}
    (mem : t ∈ rs) (a : vis t (val p.allowed)) (b : hid t (H rs (val p.allowed)))
    (give : t.gives = some (.inl y) ∨ ∃ z, t.gives = some (.inr z))
    (read : ∀ l ∈ p.reads, ∃ x ∈ l, Sum.inl x ∈ t.needs) :
    Scope.Pays source rs p.range t := by
  obtain ⟨shape,none,empty⟩ := h.shape
  refine ⟨mem,h.ok,?_,a,?_,?_,by simp [Arm.range,empty]⟩
  · have le : sub (val p.allowed) (val p.model) := by
      rw [h.back]
      exact fun _ h => .inl h
    exact body.mpr ⟨fun _ k => le _ (a _ k),fun _ k => h_mono rs le _ (b _ k)⟩
  · rcases give with g|⟨z,g⟩
    · exact ⟨_,g,by simp [Arm.range,shape,Scope.kind],by simp [Arm.range,none]⟩
    · exact ⟨_,g,by simp [Arm.range,shape,Scope.kind],by simp [Arm.range,none]⟩
  · intro q hq
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    exact read l hl

private theorem qRest : sub (erase (val crossQ.allowed) 51399) (val crossD) := by
  intro x h
  simp [erase,val,crossQ,crossD] at h ⊢
  grind

private theorem zRest : sub (erase (val crossZ.allowed) 51399) (val crossE) := by
  intro x h
  simp [erase,val,crossZ,crossE] at h ⊢
  grind

private theorem rRest : sub (val crossR.allowed) (val crossE) := by
  intro x h
  simp [val,crossR,crossE] at h ⊢
  grind

/-- 若三个范围都已计费，第二点迫使给 54772 的出口不读共同项。
    第三点迫使其唯一读者的隐后件在第二点缺失。用该后件分两类
    归纳原有隐推导，容许任意合取和环。 -/
theorem singleCross (e : Exact rs source Replay.consistent hidden)
    (kept : List (Clause Int B)) (budget : CrossBudget rs kept) :
    ∃ t ∉ kept, ∃ arm ∈ crossArms, Scope.Pays source rs arm.range t := by
  apply Classical.byContradiction
  intro no
  have take {t : Clause Int B} {p : Arm} (hp : p ∈ crossArms)
      (use : Scope.Pays source rs p.range t) : t ∈ kept :=
    Classical.byContradiction fun n => no ⟨t,n,p,hp,use⟩
  obtain ⟨⟨out,unique⟩,⟨reader,once⟩,witness⟩ := budget
  have payQ {t : Clause Int B} (use : Scope.Pays source rs crossQ.range t) : t ∈ kept :=
    take (p:=crossQ) (by simp [crossArms]) use
  have same {t : Clause Int B} (use : Scope.Pays source rs crossQ.range t)
      (g : t.gives = some (.inl 54772)) : t = out :=
    unique t (payQ use) crossQ (by simp) use g
  have onlyQ {t : Clause Int B} (use : Scope.Pays source rs crossQ.range t)
      (read : Sum.inl 51399 ∈ t.needs) : t = reader :=
    once t (payQ use) crossQ (by simp) use read
  obtain ⟨t,mt,gt,atR,btR⟩ := e.fire rHole.miss rHole.legal rHole.fix
  have useR := rHole.charge mt atR btR (.inl gt) (by simp [crossR])
  obtain rfl := unique t (take (p:=crossR) (by simp [crossArms]) useR)
    crossR (by simp) useR gt
  have notRead : Sum.inl 51399 ∉ t.needs :=
    fun m => (show (51399 : Int) ∉ crossR.allowed by decide) (atR _ m)
  obtain ⟨s,ms,gs,asQ,bsQ⟩ := e.fire qHole.miss qHole.legal qHole.fix
  obtain rfl := same (qHole.charge ms asQ bsQ (.inl gs) (by simp [crossQ])) gs
  have gap (v : Val Int) (ok : source v) (base : sub (val crossD) v) (miss : ¬v 54772) :
      ∃ z, reader.gives = some (.inr z) ∧ ¬H rs v z := by
    obtain ⟨r,m,a,b,read,g⟩ := Strong.reader_gap e qHole.miss qHole.legal qHole.fix
      ok miss (fun x h => base x (qRest x h))
    have use := qHole.charge m a b
      (g.imp_right fun ⟨z,h,_⟩ => ⟨z,h⟩) (by simp [crossQ])
    rw [← onlyQ use read]
    rcases g with g|g
    · exact (notRead ((same use g) ▸ read)).elim
    · exact g
  have okD : source (val crossD) := model_ok (by decide +kernel)
  have offD : ¬val crossD 54772 := by unfold val; decide
  obtain ⟨z,gz,_⟩ := gap _ okD (fun _ h => h) offD
  have lost (v : Val Int) (ok : source v) (base : sub (val crossD) v) (miss : ¬v 54772) :
      ¬H rs v z := by
    obtain ⟨w,gw,off⟩ := gap _ ok base miss
    obtain rfl := Sum.inr.inj (Option.some.inj (gz.symm.trans gw))
    exact off
  have offR : ¬H rs (val crossR.allowed) z := by
    have okE : source (val crossE) := model_ok (by decide +kernel)
    obtain ⟨r,m,a,b,read,g⟩ := Strong.reader_gap e zHole.miss zHole.legal zHole.fix
      okE (by unfold val; decide) zRest
    have use := zHole.charge m a b (g.imp_right fun ⟨u,h,_⟩ => ⟨u,h⟩) (by
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact ⟨51399,by decide,read⟩)
    have eq := once r (take (p:=crossZ) (by simp [crossArms]) use)
      crossZ (by simp) use read
    rw [eq,gz] at g
    rcases g with g|⟨u,h,h'⟩
    · cases g
    · obtain rfl := Sum.inr.inj (Option.some.inj h)
      exact fun on => h' (h_mono rs rRest z on)
  have lift {u} (on : H rs (val crossQ.allowed) u) : H rs (val crossD) u ∨ u = z := by
    induction on with
    | step r w m g a b ih =>
      have use := qHole.charge m a b (.inr ⟨w,g⟩) (by simp [crossQ])
      by_cases read : Sum.inl 51399 ∈ r.needs
      · rw [onlyQ use read,gz] at g
        exact .inr (Sum.inr.inj (Option.some.inj g)).symm
      obtain ⟨v,ok,base,miss,back⟩ := witness r (payQ use) use ⟨w,g⟩ read
      refine .inl (h_closed r m w g (fun x h => qRest x ⟨a x h,fun eq => read (eq ▸ h)⟩) ?_)
      intro x h
      exact (ih x h).resolve_right fun eq => lost _ ok base miss (eq ▸ back x h)
  have atD : vis s (val crossD) :=
    fun x h => qRest x ⟨asQ x h,fun eq => notRead (eq ▸ h)⟩
  have btD : hid s (H rs (val crossD)) :=
    fun x h => (lift (bsQ x h)).resolve_right fun eq => offR (eq ▸ btR x h)
  obtain ⟨x,h,present⟩ := e.model okD s ms (body.mpr ⟨atD,btD⟩)
  rw [Option.some.inj (h.symm.trans gs)] at present
  exact offD present

end MedicalHarness.Unified.LayerCosts.Eleven
