import MedicalHarness.Global.Interpretation.LabelClosure
import MedicalHarness.Unified.Core

/-! 三处受阻的条件、保真约简以及改读后极小反证的变化。 -/
namespace MedicalHarness.Unified.Branches
open Global Global.Joint Global.Interpretation
open Global.Interpretation.LabelClosure (Bad finite_core_iff monotone)

section Signed
variable {R : Law Int → Prop} {s m : Int → Prop} {a b : Int}

/-- 同次同义的单向投射已经启动。其他律、未定量和进一步的观察都不能
    使含明否的分支可达。a 是渴欲饮水，b 是渴，不需要逆向蕴含。 -/
theorem impossible_guard (projects : R ⟨[a],some b⟩)
    (fit : fits (augment R) s m) (pos : m a) (neg : m (-b)) : False := by
  obtain ⟨ok,sign⟩ := (signed_iff _ _ _).mp fit
  obtain ⟨v,e,h⟩ := ok.2 _ projects (by simpa [contains] using pos)
  exact sign b (Option.some.inj e ▸ h) neg

/-- 旧域没有明否新引进的指征。每条新律或只给出该指征，
    或以不弱于原来的前件保留原后件。仅在新坐标上改变旧赋值，
    就足以为任何旧模型构造延拓。没有假定指征会触发许可。 -/
theorem relax_extension {T : Law Int → Prop} {i : Int} (nz : i ≠ 0)
    (input : ¬s (-i))
    (weaken : ∀ q, T q → q.gives = some i ∨ ∃ r, R r ∧
      r.gives = q.gives ∧ r.gives ≠ some (-i) ∧
      ∀ x ∈ r.needs, x ≠ i ∧ x ∈ q.needs)
    (fit : fits (augment R) s m) :
    ∃ v, fits (augment T) s v ∧ ∀ x, x ≠ i → x ≠ -i → (v x ↔ m x) := by
  obtain ⟨ok,sign⟩ := (signed_iff _ _ _).mp fit
  let v := fun x => x = i ∨ (m x ∧ x ≠ -i)
  refine ⟨v,(signed_iff _ _ _).mpr ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun x k => .inr ⟨ok.1 x k,fun e => input (e ▸ k)⟩
  · intro q law hit
    rcases weaken q law with eq | ⟨r,old,e,n,sub⟩
    · exact ⟨i,eq,.inl rfl⟩
    obtain ⟨x,hx,b⟩ := ok.2 r old (fun y k =>
      ((hit _ (sub y k).2).resolve_left (sub y k).1).1)
    exact ⟨x,e.symm.trans hx,.inr ⟨b,fun f => n (f ▸ hx)⟩⟩
  · rintro x (e | ⟨h,n⟩) (f | ⟨k,t⟩)
    · omega
    · exact t (congrArg Neg.neg e)
    · exact n (by omega)
    · exact sign x h k
  · intro x h n
    simp [v,h,n]

/-- 对每份赋值逐一等价。允许任意其余约束 K，包括共享参数和真析取。
    只删除整条死律，不删去它的明否前件后把剩余部分提升为规则。 -/
theorem prune_exact (projects : R ⟨[a],some b⟩)
    (d : Law Int) (pos : a ∈ d.needs) (neg : -b ∈ d.needs) (K : (Int → Prop) → Prop) :
    (fits (augment (fun r => R r ∨ r = d)) s m ∧ K m) ↔
    (fits (augment R) s m ∧ K m) := by
  rw [signed_iff,signed_iff]
  constructor
  · rintro ⟨⟨⟨seed,all⟩,sign⟩,other⟩
    exact ⟨⟨⟨seed,fun r h => all r (.inl h)⟩,sign⟩,other⟩
  · rintro ⟨⟨ok,sign⟩,other⟩
    refine ⟨⟨⟨ok.1,?_⟩,sign⟩,other⟩
    rintro r (h|rfl)
    · exact ok.2 r h
    · intro hit
      exact (impossible_guard projects ((signed_iff _ _ _).mpr ⟨ok,sign⟩)
        (hit _ pos) (hit _ neg)).elim

/-- 改成“未见汗多便作不多”会新增判断。即使其余方证已齐，
    既未证汗多也未明否时，原分支不产生这一处的建议。 -/
theorem missing_not_negative :
    ∃ high denied advised : Prop, ¬high ∧ ¬denied ∧
      (denied → advised) ∧ ¬(¬high → advised) :=
  ⟨False,False,False,id,id,id,fun h => h id⟩
end Signed

section Sweating

/-- 任意同次决定上正向充分条件与禁令。三者之外允许有独立根据。
    p、a、b 依次为最终许可、最终建议和禁令。 -/
def compatible (p a b : Prop) :=
  ∃ allow advise ban : Prop, (p → allow) ∧ (a → advise) ∧ (b → ban) ∧
    (ban → ¬allow) ∧ (ban → ¬advise)

theorem compatible_iff (p a b : Prop) : compatible p a b ↔ ¬(b ∧ (p ∨ a)) := by
  constructor
  · rintro ⟨_,_,_,hp,ha,hb,x,y⟩ ⟨k,h|h⟩
    · exact x (hb k) (hp h)
    · exact y (hb k) (ha h)
  · exact fun h => ⟨p,a,b,id,id,id,fun k v => h ⟨k,.inl v⟩,fun k v => h ⟨k,.inr v⟩⟩

/-- 两个诊次分属不同病例，同一套读法用于二者。w 是“最喜”给最终建议，
    d 是脉证直接给最终许可，m 是本次宜麻黄汤，x、y 是两方到同法许可
    的独立桥。保留所有其余直接产生宜或可的途径 u、v。 -/
theorem simultaneous (w d m x y u v : Prop) :
    (compatible u w True ∧ compatible (d ∨ (m ∧ x) ∨ y) v True) ↔
      (¬w ∧ ¬d ∧ ¬(m ∧ x) ∧ ¬y ∧ ¬u ∧ ¬v) := by
  rw [compatible_iff,compatible_iff]
  simp only [true_and,not_or]
  exact ⟨fun h => ⟨h.1.2,h.2.1.1,h.2.1.2.1,h.2.1.2.2,h.1.1,h.2.2⟩,
    fun ⟨hw,hd,hx,hy,hu,hv⟩ => ⟨⟨hu,hw⟩,⟨⟨hd,hx,hy⟩,hv⟩⟩⟩

theorem both_live : compatible False False True ∧ compatible False False True := by
  simp [compatible_iff]

/-- 限读第 51、52 条后，同次明给太阴病脉浮仍足以由第 276 条取许可。
    对禁汗和许可取同一动作的任意其他规则扩充均不能有这样的赋值。 -/
theorem independent_permission (other advice : Prop) : ¬compatible (True ∨ other) advice True :=
  fun h => (compatible_iff _ _ _).mp h ⟨trivial,.inl (.inl trivial)⟩
end Sweating

section Recheck
variable {A : Type} {R T : Law A → Prop} {s : A → Prop}

/-- 对所有模型给出从原读到宽读的延拓即可。新表不相容仍推出原表不相容。
    此时原极小反证只要没解除就仍极小。此定理不适用于未核验的强制转用。 -/
theorem retained_core
    (lift : ∀ u, Within u s → ∀ m, fits R u m → Possible (fits T u))
    (old : MinimalBad (Bad R) s) (fails : Bad T s) : MinimalBad (Bad T) s :=
  ⟨fails,fun x h n => old.2 x h (fun ⟨m,k⟩ => n (lift _ (fun _ a => a.1) m k))⟩

/-- 若改读只放宽约束，新出现的极小反证必严格包含一个已经解除的旧极小反证。
    旧极小组全部重放也不等于已列出全部新极小组。 -/
theorem displaced_core
    (lift : ∀ u, Within u s → ∀ m, fits R u m → Possible (fits T u))
    (now : MinimalBad (Bad T) s) (fresh : ¬MinimalBad (Bad R) s) :
    ∃ xs : List A, Within (· ∈ xs) s ∧ ¬Within s (· ∈ xs) ∧
      MinimalBad (Bad R) (· ∈ xs) ∧ Possible (fits T (· ∈ xs)) := by
  have old : Bad R s := fun ⟨m,h⟩ => now.1 (lift _ (fun _ a => a) m h)
  obtain ⟨xs,sub,core⟩ := (finite_core_iff R s).mp old
  have proper : ¬Within s (· ∈ xs) := by
    intro rev
    have e : (· ∈ xs) = s := funext fun x => propext ⟨sub x,rev x⟩
    exact fresh (e ▸ core)
  refine ⟨xs,sub,proper,core,Classical.byContradiction fun h => proper ?_⟩
  exact ((Joint.minimal_iff (monotone T) s).mp now).2 _ sub h

/-- 不论改变是否放宽，无改动的一段推导可以转用。允许其余规则任意不同。 -/
theorem common_proof (incl : ∀ r, R r → T r) (bad : Bad R s) : Bad T s :=
  fun ⟨m,h⟩ => bad ⟨m,h.1,fun r k => h.2 r (incl r k)⟩
end Recheck

section Priority
variable {X J : Type}

/-- X 是除待定终端判断外的完整解释，J 标示动作、时点与宜或可。
    只有验过其余约束均不读取这些终端真假后，才允许这样分解。 -/
def background (s : X → Prop) (hard ban : X → J → Prop) (x : X) :=
  s x ∧ ∀ j, hard x j → ¬ban x j

def priority (s : X → Prop) (hard ban offer : X → J → Prop) (m : X × (J → Prop)) :=
  s m.1 ∧ (∀ j, hard m.1 j → m.2 j) ∧ (∀ j, ban m.1 j → ¬m.2 j) ∧
    ∀ j, offer m.1 j → ¬ban m.1 j → m.2 j

variable {s : X → Prop} {hard ban offer : X → J → Prop}

/-- 对每个固定背景，允许扩充优先判断当且仅当强制依据与禁令相容。
    这是模型投影等式，不要求对可撤回的输出使用单调推理。 -/
theorem priority_projection (s : X → Prop) (hard ban offer : X → J → Prop) (x : X) :
    (∃ v, priority s hard ban offer (x,v)) ↔ background s hard ban x := by
  -- 对齐的键已经是同次、同法、同一语气的 j。先按完整背景剔除被禁的指征。
  have test := Core.signed (fun j => hard x j ∨ (offer x j ∧ ¬ban x j)) (ban x) id
  simp [or_imp,forall_and] at test
  simp only [priority,background,exists_and_left]
  simpa only [and_assoc,and_left_comm,and_comm] using and_congr_right (a := s x) (fun _ => test)

/-- 指征已经有据时，对所有补全都必须给最终结论恰要求禁令不再可能。
    选取某一份无禁令的赋值远远不够。 -/
theorem priority_forced (j : J) (ready : ∀ x, background s hard ban x → offer x j) :
    Forced (priority s hard ban offer) (fun m => m.2 j) ↔
    Forced (background s hard ban) (fun x => ¬ban x j) := by
  have exactness : ExactProjection (background s hard ban) (priority s hard ban offer)
      Prod.fst := by
    apply Core.projection
    · exact fun m h => (priority_projection _ _ _ _ _).mp ⟨m.2,h⟩
    · intro x h
      obtain ⟨v,k⟩ := (priority_projection _ _ _ offer _).mpr h
      exact ⟨(x,v),k,rfl⟩
  rw [projection_forced exactness]
  refine and_congr_right fun _ => ⟨fun f m h b => h.2.2.1 j b (f m h),?_⟩
  intro f m h
  exact h.2.2.2 j (ready _ ((exactness _).mpr ⟨m,h,rfl⟩)) (f m h)

/-- 与求解器和优先策略无关的损失下界。若一份只补证的记录可以实现，
    且其中有同次禁令，则原记录不可能强制相斥结论。 -/
theorem loss_bound {M : Type} {small large answer forbidden : M → Prop}
    (forget : ∀ m, large m → small m) (witness : ∃ m, large m ∧ forbidden m)
    (exclusion : ∀ m, small m → forbidden m → ¬answer m) :
    ¬Forced small answer := by
  obtain ⟨m,h,b⟩ := witness
  exact fun f => exclusion m (forget m h) b (f.2 m (forget m h))
end Priority

end MedicalHarness.Unified.Branches
