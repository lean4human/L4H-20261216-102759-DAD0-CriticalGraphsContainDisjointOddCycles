import Target

/- Odd cycles in critical graphs. The proof uses the shortest odd circuit
and recoloring arguments of Brown and Jung (1969), Section 2. -/

open SimpleGraph
namespace OddPack

variable {n : ℕ}

def Paint (G : SimpleGraph (Fin n)) (S : Set (Fin n)) (r : ℕ) : Prop :=
  ∃ f : Fin n → ℕ, (∀ x ∈ S, f x < r) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

def Pack (G : SimpleGraph (Fin n)) (S : Set (Fin n)) (k : ℕ) : Prop :=
  ∃ (base : Fin k → Fin n) (cycle : (i : Fin k) → G.Walk (base i) (base i)),
    (∀ i, (cycle i).IsCycle ∧ Odd (cycle i).length) ∧
    (∀ i, ∀ v ∈ (cycle i).support, v ∈ S) ∧
    Pairwise (fun i j =>
      Disjoint {v : Fin n | v ∈ (cycle i).support}
        {v : Fin n | v ∈ (cycle j).support})

def Triangle (G : SimpleGraph (Fin n)) (S : Set (Fin n)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

end OddPack

open SimpleGraph

namespace OddPack

private theorem shortest {V : Type} {G : SimpleGraph V} {x : V}
    (p : G.Walk x x) (odd : Odd p.length)
    (minimal : ∀ y, ∀ q : G.Walk y y, Odd q.length → p.length ≤ q.length) :
    p.IsCycle := by
  have one : p.length ≠ 1 := fun eq =>
    (Walk.exists_length_eq_one_iff.mp ⟨p,eq⟩).ne rfl
  have len : 3 ≤ p.length := by obtain ⟨k,hk⟩ := odd; omega
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,len⟩
  cases p with
  | nil => simp at len
  | @cons a b _ e t =>
    simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy]
    apply Walk.isPath_iff_isSubwalk_imp_nil.mpr
    intro y w hw
    obtain ⟨l,r,rfl⟩ := hw
    by_contra pos
    have positive := Walk.not_nil_iff_lt_length.mp pos
    by_cases ow : Odd w.length
    · have bound := minimal y w ow
      simp only [Walk.length_cons,Walk.length_append] at bound
      omega
    · let q := Walk.cons e (l.append r)
      have even := Nat.not_odd_iff_even.mp ow
      have oq : Odd q.length := by
        obtain ⟨j,hj⟩ := even
        obtain ⟨k,hk⟩ := odd
        simp only [Walk.length_cons,Walk.length_append] at hk
        refine ⟨k-j,?_⟩
        simp only [q,Walk.length_cons,Walk.length_append]
        omega
      have bound := minimal _ q oq
      simp only [q,Walk.length_cons,Walk.length_append] at bound
      omega

private theorem exists_odd_cycle {V : Type} {G : SimpleGraph V} (h : ¬ G.Colorable 2) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ Odd p.length := by
  classical
  rw [two_colorable_iff_forall_loop_even] at h
  push Not at h
  obtain ⟨v,p,hp⟩ := h
  let P (n : ℕ) := ∃ x, ∃ w : G.Walk x x, Odd w.length ∧ w.length = n
  have ex : ∃ n, P n := ⟨_,v,p,Nat.not_even_iff_odd.mp hp,rfl⟩
  obtain ⟨x,w,ow,eq⟩ := Nat.find_spec ex
  refine ⟨x,w,shortest w ow ?_,ow⟩
  intro y q oq
  rw [eq]
  exact Nat.find_min' ex ⟨y,q,oq,rfl⟩

variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem odd_cycle (S : Set (Fin n)) (h : ¬ Paint G S 2) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ Odd c.length ∧ ∀ w ∈ c.support, w ∈ S := by
  classical
  have bad : ¬ (G.induce S).Colorable 2 := by
    rintro ⟨f⟩
    apply h
    refine ⟨fun x => if hx : x ∈ S then (f ⟨x,hx⟩).val else 0, ?_, ?_⟩
    · intro x hx
      simp only [hx, dite_true]
      exact (f ⟨x,hx⟩).isLt
    · intro x hx y hy e
      simp only [hx, hy, dite_true]
      exact fun eq => f.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e) (Fin.ext eq)
  obtain ⟨x,w,cyc,odd⟩ := exists_odd_cycle bad
  let f : G.induce S →g G := ⟨Subtype.val,fun h => h⟩
  have inj : Function.Injective f := Subtype.val_injective
  refine ⟨x.val,w.map f,cyc.map inj,by simpa using odd,?_⟩
  intro y hy
  rw [Walk.support_map] at hy
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
  exact z.property

theorem odd_not_paint (S : Set (Fin n)) {v : Fin n} (p : G.Walk v v)
    (odd : Odd p.length) (within : ∀ u ∈ p.support, u ∈ S) : ¬ Paint G S 2 := by
  rintro ⟨f,bound,diff⟩
  have color : (G.induce S).Colorable 2 := by
    refine ⟨⟨fun x => ⟨f x.val,bound x.val x.property⟩,?_⟩⟩
    intro x y adj
    exact fun eq => diff x.val x.property y.val y.property adj (congrArg Fin.val eq)
  have ev := two_colorable_iff_forall_loop_even.mp color _ (p.induce S within)
  have eq := congrArg Walk.length (Walk.map_induce (s := S) p within)
  rw [Walk.length_map] at eq
  exact (Nat.not_even_iff_odd.mpr odd) (eq ▸ ev)

end OddPack

open SimpleGraph
namespace OddPack

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
  {x a b c v : Fin n} {m : ℕ}

private theorem arc_bound (nt : ¬ Triangle G S) (hx : x ∈ S)
    (xa : G.Adj x a) (xb : G.Adj x b) (ne : a ≠ b) (p : G.Walk a b)
    (inside : ∀ u ∈ p.support, u ∈ S)
    (lower : ∀ z (w : G.Walk z z), Odd w.length → (∀ u ∈ w.support, u ∈ S) → m ≤ w.length) :
    2 ≤ p.length ∧ (Odd p.length → m ≤ p.length + 2) := by
  constructor
  · have nonzero : p.length ≠ 0 := fun h => ne (Walk.exists_length_eq_zero_iff.mp ⟨p,h⟩)
    have not_one : p.length ≠ 1 := fun h => nt
      ⟨x,hx,a,inside _ p.start_mem_support,b,inside _ p.end_mem_support,
        xa,Walk.exists_length_eq_one_iff.mp ⟨p,h⟩,xb.symm⟩
    omega
  · intro ho
    let q := p.append (.cons xb.symm (.cons xa .nil))
    have len : q.length = p.length + 2 := by simp [q]
    rw [← len]
    apply lower a q
    · rw [len, Nat.odd_iff]
      rw [Nat.odd_iff] at ho
      omega
    · intro u hu
      rw [Walk.mem_support_append_iff] at hu
      rcases hu with h|h
      · exact inside _ h
      simp at h
      rcases h with rfl | rfl | rfl
      · exact inside _ p.end_mem_support
      · exact hx
      · exact inside _ p.start_mem_support

private theorem three_arcs (nt : ¬ Triangle G S) (hx : x ∈ S)
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : G.Walk a b) (q : G.Walk b c) (r : G.Walk c a)
    (inside : ∀ u ∈ p.support, u ∈ S) (inside' : ∀ u ∈ q.support, u ∈ S)
    (inside'' : ∀ u ∈ r.support, u ∈ S)
    (len : p.length + q.length + r.length = m) (odd : Odd m)
    (lower : ∀ z (w : G.Walk z z), Odd w.length → (∀ u ∈ w.support, u ∈ S) → m ≤ w.length) :
    False := by
  have hp := arc_bound nt hx xa xb ab p inside lower
  have hq := arc_bound nt hx xb xc bc q inside' lower
  have hr := arc_bound nt hx xc xa ac.symm r inside'' lower
  simp only [Nat.odd_iff] at hp hq hr odd
  omega

theorem no_three_neighbors (nt : ¬ Triangle G S) (hx : x ∈ S)
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : G.Walk v v) (odd : Odd p.length)
    (inside : ∀ u ∈ p.support, u ∈ S)
    (lower : ∀ z (w : G.Walk z z), Odd w.length → (∀ u ∈ w.support, u ∈ S) → p.length ≤ w.length)
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hc : c ∈ p.support) : False := by
  let d := p.rotate a ha
  have db : b ∈ d.support := (p.mem_support_rotate_iff a ha).mpr hb
  have dc : c ∈ d.support := (p.mem_support_rotate_iff a ha).mpr hc
  have len : d.length = p.length := p.length_rotate a ha
  have sub : ∀ u ∈ d.support, u ∈ S := fun u hu =>
    inside _ ((p.mem_support_rotate_iff a ha).mp hu)
  obtain ⟨q, r, eq⟩ := Walk.mem_support_iff_exists_append.mp db
  rw [eq, Walk.mem_support_append_iff] at dc
  rw [eq, Walk.length_append] at len
  rw [eq] at sub
  simp only [Walk.mem_support_append_iff] at sub
  rcases dc with hit|hit
  · obtain ⟨s,t,rfl⟩ := Walk.mem_support_iff_exists_append.mp hit
    simp only [Walk.mem_support_append_iff] at sub
    rw [Walk.length_append] at len
    exact three_arcs nt hx xa xc xb ac ab bc.symm s t r
      (fun u hu => sub u (.inl (.inl hu))) (fun u hu => sub u (.inl (.inr hu)))
      (fun u hu => sub u (.inr hu)) len odd lower
  · obtain ⟨s,t,rfl⟩ := Walk.mem_support_iff_exists_append.mp hit
    simp only [Walk.mem_support_append_iff] at sub
    rw [Walk.length_append, ← Nat.add_assoc] at len
    exact three_arcs nt hx xa xb xc ab ac bc q s t
      (fun u hu => sub u (.inl hu)) (fun u hu => sub u (.inr (.inl hu)))
      (fun u hu => sub u (.inr (.inr hu))) len odd lower

end OddPack

open SimpleGraph
namespace OddPack

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem add_color (W : Finset (Fin n)) (v : Fin n)
    (paint : Paint G (W.erase v) 2) : Paint G W 3 := by
  obtain ⟨f, hf, diff⟩ := paint
  refine ⟨fun u => if u = v then 2 else f u, ?_, ?_⟩
  · intro u hu
    dsimp only
    split
    · decide
    · rename_i ne
      exact Nat.lt_succ_of_lt (hf _ (Finset.mem_erase.mpr ⟨ne,hu⟩))
  · intro a ha b hb e
    dsimp only
    split_ifs with av bv bv
    · exact (e.ne (av.trans bv.symm)).elim
    · exact (hf _ (Finset.mem_erase.mpr ⟨bv,hb⟩)).ne'
    · exact (hf _ (Finset.mem_erase.mpr ⟨av,ha⟩)).ne
    · exact diff a (Finset.mem_erase.mpr ⟨av,ha⟩) b (Finset.mem_erase.mpr ⟨bv,hb⟩) e

/-- An odd closed walk of least length has a three-colorable vertex set.
An outside vertex cannot meet it three times in a triangle-free graph. -/
theorem sparse (G : SimpleGraph (Fin n)) (S : Set (Fin n))
    (nt : ¬ Triangle G S) (nb : ¬ Paint G S 2) :
    ∃ W : Set (Fin n), W ⊆ S ∧ ¬ Paint G W 2 ∧ Paint G W 3 ∧
      ∀ x ∈ S \ W, ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
        G.Adj x a → G.Adj x b → G.Adj x c → a ≠ b → a ≠ c → b ≠ c → False := by
  classical
  let P (m : ℕ) := ∃ v, ∃ p : G.Walk v v, p.length = m ∧ Odd p.length ∧
    ∀ u ∈ p.support, u ∈ S
  have ex : ∃ m, P m := by
    obtain ⟨v,p,_,odd,sub⟩ := odd_cycle G S nb
    exact ⟨_,v,p,rfl,odd,sub⟩
  obtain ⟨v,p,len,odd,sub⟩ := Nat.find_spec ex
  have lower (z) (q : G.Walk z z) (ho : Odd q.length) (hs : ∀ u ∈ q.support, u ∈ S) :
      p.length ≤ q.length := by
    rw [len]
    exact Nat.find_min' ex ⟨z,q,rfl,ho,hs⟩
  let W := p.support.tail.toFinset
  have pos : ¬ p.Nil := by
    rw [← Walk.length_eq_zero_iff]
    have := Nat.odd_iff.mp odd
    omega
  have mem : v ∈ W := List.mem_toFinset.mpr (p.end_mem_tail_support pos)
  have all (u) (hu : u ∈ p.support) : u ∈ W := by
    rcases (p.mem_support_iff).mp hu with rfl | h
    · exact mem
    · exact List.mem_toFinset.mpr h
  have fromW (u) (hu : u ∈ W) : u ∈ p.support :=
    List.mem_of_mem_tail (List.mem_toFinset.mp hu)
  have inside : (W : Set (Fin n)) ⊆ S := fun u hu => sub u (fromW u hu)
  refine ⟨W, inside, odd_not_paint G W p odd all, add_color W v ?_, ?_⟩
  · by_contra bad
    obtain ⟨z,q,cyc,ho,hs⟩ := odd_cycle G (W.erase v) bad
    have le := lower z q ho (fun u hu => inside (Finset.mem_erase.mp (hs u hu)).2)
    have small : q.support.tail.toFinset ⊆ W.erase v :=
      fun u hu => hs u (List.mem_of_mem_tail (List.mem_toFinset.mp hu))
    have count := Finset.card_le_card small
    rw [List.toFinset_card_of_nodup cyc.support_nodup, List.length_tail, Walk.length_support,
      Finset.card_erase_of_mem mem] at count
    have cap : W.card ≤ p.length := by
      simpa using List.toFinset_card_le p.support.tail
    have nonempty := Finset.card_pos.mpr ⟨v,mem⟩
    omega
  · intro x hx a ha b hb c hc xa xb xc ab ac bc
    exact no_three_neighbors nt hx.1 xa xb xc ab ac bc p odd sub lower
      (fromW a ha) (fromW b hb) (fromW c hc)

end OddPack

open SimpleGraph
namespace OddPack

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S W : Set (Fin n)} {r : ℕ}

theorem Paint.restrict {T : Set (Fin n)} (h : Paint G S r) (sub : T ⊆ S) :
    Paint G T r := by
  obtain ⟨f,b,c⟩ := h
  exact ⟨f,fun x hx => b x (sub hx),fun x hx y hy => c x (sub hx) y (sub hy)⟩

theorem paint_add (left : Paint G W 3) (right : Paint G (S \ W) r) :
    Paint G S (r+3) := by
  classical
  obtain ⟨f,bf,cf⟩ := left
  obtain ⟨g,bg,cg⟩ := right
  refine ⟨fun x => if x ∈ W then f x else g x + 3, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · rename_i hw
      have := bf x hw
      omega
    · rename_i hw
      have := bg x ⟨hx,hw⟩
      omega
  · intro x hx y hy e
    dsimp only
    split_ifs with a b b
    · exact cf x a y b e
    · have := bf x a
      omega
    · have := bf y b
      omega
    · exact fun eq => cg x ⟨hx,a⟩ y ⟨hy,b⟩ e (Nat.add_right_cancel eq)

def Few (G : SimpleGraph (Fin n)) (W : Set (Fin n)) (x : Fin n) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, G.Adj x a → G.Adj x b → G.Adj x c →
    a ≠ b → a ≠ c → b ≠ c → False

/-- Reuse the colors of W on the independent set of exterior vertices
of color zero. Each such vertex has at most two neighbors in W. -/
theorem reuse (left : Paint G W 3) (g : Fin n → ℕ)
    (bg : ∀ x ∈ S \ W, g x < r)
    (cg : ∀ x ∈ S \ W, ∀ y ∈ S \ W, G.Adj x y → g x ≠ g y)
    (few : ∀ x ∈ S \ W, g x = 0 → Few G W x) (pos : 0 < r) :
    Paint G S (r+2) := by
  classical
  obtain ⟨f,bf,cf⟩ := left
  have missing (x : Fin n) : ∃ i : ℕ, i < 3 ∧
      (x ∈ S \ W → g x = 0 → ∀ y ∈ W, G.Adj x y → i ≠ f y) := by
    by_contra! bad
    obtain ⟨hx,hg,a,ha,ea,fa⟩ := bad 0 (by decide)
    obtain ⟨_,_,b,hb,eb,fb⟩ := bad 1 (by decide)
    obtain ⟨_,_,c,hc,ec,fc⟩ := bad 2 (by decide)
    exact few x hx hg a ha b hb c hc ea eb ec (by grind) (by grind) (by grind)
  choose h bh ch using missing
  let k := fun x => if g x = 0 then h x else g x + 2
  have cross (x) (hx : x ∈ S \ W) (y) (hy : y ∈ W) (e : G.Adj x y) :
      k x ≠ f y := by
    unfold k
    split
    · exact ch x hx (by assumption) y hy e
    · have := bf y hy
      omega
  refine ⟨fun x => if x ∈ W then f x else k x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · rename_i hw
      have := bf x hw
      omega
    · rename_i hw
      have := bg x ⟨hx,hw⟩
      have := bh x
      unfold k
      split <;> omega
  · intro x hx y hy e
    dsimp only
    split_ifs with a b b
    · exact cf x a y b e
    · exact (cross y ⟨hy,b⟩ x a e.symm).symm
    · exact cross x ⟨hx,a⟩ y b e
    · have ne := cg x ⟨hx,a⟩ y ⟨hy,b⟩ e
      have lx := bh x
      have ly := bh y
      unfold k
      split_ifs <;> omega

theorem paint_triple (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    Paint G {a,b,c} 3 := by
  refine ⟨fun x => if x = a then 0 else if x = b then 1 else 2,?_,?_⟩
  · intro x _
    dsimp only
    split_ifs <;> decide
  · intro x hx y hy e
    have ne := e.ne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    dsimp only
    split_ifs <;> grind

theorem triangle_hard {a b c : Fin n} (ab : G.Adj a b) (bc : G.Adj b c)
    (ca : G.Adj c a) : ¬ Paint G {a,b,c} 2 := by
  rintro ⟨f,bound,diff⟩
  have ha : a ∈ ({a,b,c} : Set (Fin n)) := by simp
  have hb : b ∈ ({a,b,c} : Set (Fin n)) := by simp
  have hc : c ∈ ({a,b,c} : Set (Fin n)) := by simp
  have l₁ := bound a ha
  have l₂ := bound b hb
  have l₃ := bound c hc
  have d₁ := diff a ha b hb ab
  have d₂ := diff b hb c hc bc
  have d₃ := diff c hc a ha ca
  omega

end OddPack

open SimpleGraph
namespace OddPack

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {S W : Set (Fin n)}

def Blocks (G : SimpleGraph (Fin n)) (S : Set (Fin n)) (k : ℕ) : Prop :=
  ∃ B : Fin k → Set (Fin n), (∀ i, B i ⊆ S ∧ ¬ Paint G (B i) 2) ∧
    Pairwise (fun i j => Disjoint (B i) (B j))

theorem Blocks.pack (h : Blocks G S k) : Pack G S k := by
  obtain ⟨B,good,sep⟩ := h
  choose v c valid using fun i => odd_cycle G (B i) (good i).2
  refine ⟨v,c,fun i => ⟨(valid i).1,(valid i).2.1⟩,
    fun i w hw => (good i).1 ((valid i).2.2 w hw),?_⟩
  intro i j ij
  exact (sep ij).mono (fun w hw => (valid i).2.2 w hw) (fun w hw => (valid j).2.2 w hw)

theorem one_block (h : ¬ Paint G S 2) : Blocks G S 1 := by
  refine ⟨fun _ => S,fun _ => ⟨Set.Subset.rfl,h⟩,?_⟩
  exact fun i j ne => (ne (Subsingleton.elim i j)).elim

theorem add_block (sub : W ⊆ S) (bad : ¬ Paint G W 2)
    (h : Blocks G (S \ W) k) : Blocks G S (k+1) := by
  obtain ⟨B,good,sep⟩ := h
  have disj (i) : Disjoint W (B i) :=
    Set.disjoint_left.mpr fun _ hw hb => ((good i).1 hb).2 hw
  refine ⟨Fin.cons W B,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro sub bad
    | succ i =>
      rw [Fin.cons_succ]
      exact ⟨fun _ hx => ((good i).1 hx).1,(good i).2⟩
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · simpa using disj _
    · simpa using (disj _).symm
    · simp only [Fin.cons_succ]
      exact sep (fun e => ne (congrArg Fin.succ e))

theorem Paint.more {r s : ℕ} (h : Paint G S r) (le : r ≤ s) : Paint G S s := by
  obtain ⟨f,b,c⟩ := h
  exact ⟨f,fun x hx => (b x hx).trans_le le,c⟩

theorem triple_sub {a b c : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    ({a,b,c} : Set (Fin n)) ⊆ S := by
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

private theorem find_block (h : ¬ Paint G S 2) :
    ∃ W ⊆ S, ¬ Paint G W 2 ∧ Paint G W 3 := by
  by_cases tri : Triangle G S
  · obtain ⟨a,ha,b,hb,c,hc,ab,bc,ca⟩ := tri
    exact ⟨_,triple_sub ha hb hc,triangle_hard ab bc ca,paint_triple G a b c⟩
  obtain ⟨W,sub,bad,three,_⟩ := sparse G S tri h
  exact ⟨W,sub,bad,three⟩

/-- Removing a minimal non-bipartite block costs at most three colors. -/
theorem coarse (hk : 1 ≤ k) (no : ¬ Blocks G S k) : Paint G S (3*k-1) := by
  induction k, hk using Nat.le_induction generalizing S with
  | base =>
    by_contra h
    exact no (one_block h)
  | succ k hk ih =>
    by_cases bip : Paint G S 2
    · exact bip.more (by omega)
    obtain ⟨W,sub,bad,three⟩ := find_block bip
    have rem := ih (S := S \ W) (fun h => no (add_block sub bad h))
    exact (paint_add three rem).more (by omega)

theorem triangle_free (hk : 2 ≤ k) (no : ¬ Blocks G S k) (nt : ¬ Triangle G S) :
    Paint G S (3*k-2) := by
  by_cases bip : Paint G S 2
  · exact bip.more (by omega)
  obtain ⟨W,sub,bad,three,few⟩ := sparse G S nt bip
  have absent : ¬ Blocks G (S \ W) (k-1) := by
    intro h
    apply no
    simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using add_block sub bad h
  obtain ⟨g,b,c⟩ := coarse (by omega) absent
  exact (reuse three g b c (fun x hx _ => few x hx) (by omega)).more (by omega)

end OddPack

open SimpleGraph
namespace OddPack

variable {n : ℕ}

/-- Each side of a bipartition of the complement must contain a
common neighbor of all three triangle vertices. -/
theorem two_common (G : SimpleGraph (Fin n)) (S : Set (Fin n))
    (hard : ¬ Paint G S 4)
    (rest : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → G.Adj c a →
      Paint G (S \ {a,b,c}) 2)
    (a : Fin n) (ha : a ∈ S) (b : Fin n) (hb : b ∈ S) (c : Fin n) (hc : c ∈ S)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      G.Adj y a ∧ G.Adj y b ∧ G.Adj y c := by
  obtain ⟨g,bg,cg⟩ := rest a ha b hb c hc ab bc ca
  have side (q : ℕ) (hq : q < 2) :
      ∃ x ∈ S, g x = q ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c := by
    by_contra! no
    apply hard
    let h := fun x => if g x = q then 0 else 1
    refine reuse (r := 2) (paint_triple G a b c) h ?_ ?_ ?_ (by decide)
    · intro x _
      unfold h
      split <;> decide
    · intro x hx y hy e
      have bx := bg x hx
      have by' := bg y hy
      have sep := cg x hx y hy e
      unfold h
      split_ifs <;> omega
    · intro x hx he u hu v hv w hw xu xv xw uv uw vw
      have eq : g x = q := by simpa [h] using he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hw
      exact no x hx.1 eq (by grind) (by grind) (by grind)
  obtain ⟨x,hx,x0,xa,xb,xc⟩ := side 0 (by decide)
  obtain ⟨y,hy,y1,ya,yb,yc⟩ := side 1 (by decide)
  exact ⟨x,hx,y,hy,by grind,xa,xb,xc,ya,yb,yc⟩

end OddPack

open SimpleGraph
namespace OddPack

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Set (Fin n)}

private theorem isolated_five (W : Finset (Fin n)) (inside : (W : Set (Fin n)) ⊆ S)
    (card : W.card = 5) (clique : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → G.Adj a b)
    (rest : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → G.Adj c a →
      Paint G (S \ {a,b,c}) 2)
    (x : Fin n) (hx : x ∈ S \ (W : Set (Fin n))) (a : Fin n) (ha : a ∈ W)
    (b : Fin n) (hb : b ∈ W) (xa : G.Adj x a) (xb : G.Adj x b) : a = b := by
  by_contra ne
  have two := rest x hx.1 a (inside ha) b (inside hb) xa (clique a ha b hb ne) xb.symm
  have large : 2 < ((W.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ne,hb⟩),
      Finset.card_erase_of_mem ha,card]
    decide
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩ := Finset.two_lt_card_iff.mp large
  have avoid (z) (hz : z ∈ (W.erase a).erase b) :
      z ∈ W ∧ z ∈ S \ ({x,a,b} : Set (Fin n)) := by
    simp only [Finset.mem_erase] at hz
    have n : z ≠ x := fun h => hx.2 (h ▸ hz.2.2)
    exact ⟨hz.2.2,inside hz.2.2,by simp [n,hz.1,hz.2.1]⟩
  obtain ⟨um,us⟩ := avoid _ hu
  obtain ⟨vm,vs⟩ := avoid _ hv
  obtain ⟨wm,ws⟩ := avoid _ hw
  apply triangle_hard (clique u um v vm uv) (clique v vm w wm vw) (clique w wm u um uw.symm)
  apply two.restrict
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

theorem five_core (G : SimpleGraph (Fin n)) (S : Set (Fin n))
    (T : Triangle G S) (hard : ¬ Paint G S 4)
    (rest : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → G.Adj c a →
      Paint G (S \ {a,b,c}) 2) :
    ∃ W : Set (Fin n), W ⊆ S ∧ W.ncard ≤ 5 ∧ Paint G (S \ W) 2 ∧
      ∀ x ∈ S \ W, ∀ a ∈ W, ∀ b ∈ W, G.Adj x a → G.Adj x b → a = b := by
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,ca⟩ := T
  obtain ⟨x,hx,y,hy,ne,xa,xb,xc,ya,yb,yc⟩ :=
    two_common G S hard rest a ha b hb c hc ab bc ca
  have xy : G.Adj x y := by
    by_contra miss
    obtain ⟨p,hp,q,hq,pq,pa,pb,px,qa,qb,qx⟩ :=
      two_common G S hard rest a ha b hb x hx ab xb.symm xa
    have pick : ∃ z ∈ S, z ≠ c ∧ G.Adj z a ∧ G.Adj z b ∧ G.Adj z x := by
      by_cases pc : p = c
      · exact ⟨q,hq,by grind,qa,qb,qx⟩
      · exact ⟨p,hp,pc,pa,pb,px⟩
    obtain ⟨z,hz,zc,za,zb,zx⟩ := pick
    have zy : z ≠ y := fun h => miss (h ▸ zx.symm)
    have two := rest b hb c hc y hy bc yc.symm yb
    apply triangle_hard xa za.symm zx
    apply two.restrict
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨hx, by simp [xb.ne,xc.ne,ne]⟩
    · exact ⟨ha, by simp [ab.ne,ca.ne',ya.ne']⟩
    · exact ⟨hz, by simp [zb.ne,zc,zy]⟩
  let W : Finset (Fin n) := {a,b,c,x,y}
  have inside : (W : Set (Fin n)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_coe,W,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  have card : W.card = 5 := by
    simp [W,ab.ne,ca.ne',xa.ne',ya.ne',bc.ne,xb.ne',yb.ne',xc.ne',yc.ne',ne]
  have clique : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.Adj u v := by
    intro u hu v hv diff
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu hv
    grind [SimpleGraph.adj_comm]
  refine ⟨W, inside, ?_, ?_, isolated_five W inside card clique rest⟩
  · rw [Set.ncard_coe_finset,card]
  · apply (rest a ha b hb c hc ab bc ca).restrict
    apply Set.sdiff_subset_sdiff_right
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;> simp [W]

end OddPack

namespace OddPack

theorem extend_four {n : ℕ} (G : SimpleGraph (Fin n)) (S U W : Set (Fin n)) (r : ℕ)
    (size : U.ncard + 4 ≤ r) (core : Paint G (U ∪ W) r)
    (outer : Paint G (S \ (U ∪ W)) 2)
    (atMost : ∀ x ∈ S \ (U ∪ W), ∀ a ∈ W, ∀ b ∈ W, G.Adj x a → G.Adj x b → a = b) :
    Paint G S r := by
  classical
  obtain ⟨f, hf, proper⟩ := core
  obtain ⟨g, hg, bip⟩ := outer
  let pool := Finset.range r \ U.toFinset.image f
  have enough : Fintype.card (Fin 2 × Bool) ≤ Fintype.card ↥pool := by
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    refine le_trans ?_ (Finset.le_card_sdiff (U.toFinset.image f) (Finset.range r))
    rw [Finset.card_range]
    have h := Finset.card_image_le (s := U.toFinset) (f := f)
    rw [Set.ncard_eq_toFinset_card'] at size
    omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le enough
  let row (x : Fin n) : Fin 2 := ⟨g x % 2, Nat.mod_lt _ (by decide)⟩
  let col (x : Fin n) (b : Bool) : ℕ := (pick (row x, b)).val
  have inject {x y : Fin n} {b c : Bool} (h : col x b = col y c) :
      (row x, b) = (row y, c) :=
    pick.injective (Subtype.ext h)
  let flip (x : Fin n) := decide (∃ a ∈ W, G.Adj x a ∧ col x false = f a)
  have cross (x : Fin n) (hx : x ∈ S \ (U ∪ W)) (y : Fin n) (hy : y ∈ U ∪ W)
      (adj : G.Adj x y) : col x (flip x) ≠ f y := by
    intro bad
    rcases hy with hu | hw
    · exact (Finset.mem_sdiff.mp (pick (row x, flip x)).property).2
        (Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr hu, bad.symm⟩)
    · cases h : flip x with
      | false =>
        rw [h] at bad
        exact (of_decide_eq_false h) ⟨y, hw, adj, bad⟩
      | true =>
        rw [h] at bad
        obtain ⟨a, ha, hxa, hit⟩ := of_decide_eq_true h
        have eq := atMost x hx a ha y hw hxa adj
        subst a
        exact Bool.false_ne_true (congrArg Prod.snd (inject (hit.trans bad.symm)))
  refine ⟨fun x => if x ∈ U ∪ W then f x else col x (flip x), ?_, ?_⟩
  · intro x _
    dsimp only
    split
    · exact hf x ‹_›
    · exact Finset.mem_range.mp (Finset.mem_sdiff.mp (pick (row x, flip x)).property).1
  · intro x hx y hy adj
    by_cases cx : x ∈ U ∪ W <;> by_cases cy : y ∈ U ∪ W <;> simp only [cx, cy, ite_true, ite_false]
    · exact proper x cx y cy adj
    · exact (cross y ⟨hy, cy⟩ x cx adj.symm).symm
    · exact cross x ⟨hx, cx⟩ y cy adj
    · intro bad
      have e := congrArg Fin.val (congrArg Prod.fst (inject bad))
      exact bip x ⟨hx, cx⟩ y ⟨hy, cy⟩ adj (by
        simpa only [row, Nat.mod_eq_of_lt (hg x ⟨hx, cx⟩), Nat.mod_eq_of_lt (hg y ⟨hy, cy⟩)] using e)

end OddPack

open SimpleGraph

namespace OddPack

theorem critical_paint {n r : ℕ} (G : SimpleGraph (Fin n))
    (chi : G.chromaticNumber = ((r+1 : ℕ) : ℕ∞))
    (crit : ∀ H : G.Subgraph, H < ⊤ → H.coe.chromaticNumber < G.chromaticNumber) :
    (¬ Paint G Set.univ r) ∧ ∀ S : Set (Fin n), S.ncard < n → Paint G S r := by
  classical
  rw [Nat.cast_add_one] at chi
  constructor
  · rintro ⟨f,bound,diff⟩
    apply (chromaticNumber_eq_iff_colorable_not_colorable.mp chi).2
    refine ⟨⟨fun x => ⟨f x,bound x (Set.mem_univ _)⟩,?_⟩⟩
    intro x y e
    exact fun eq => diff x (Set.mem_univ _) y (Set.mem_univ _) e (congrArg Fin.val eq)
  · intro S small
    let H := (⊤ : G.Subgraph).induce S
    have proper : H < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro eq
      have all : S = Set.univ := congrArg Subgraph.verts eq
      simp [all] at small
    have lt : (G.induce S).chromaticNumber < (r : ℕ∞) + 1 := by
      rw [induce_eq_coe_induce_top, ← chi]
      exact crit H proper
    obtain ⟨f⟩ := chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one lt)
    refine ⟨fun x => if hx : x ∈ S then (f ⟨x,hx⟩).val else 0,?_,?_⟩
    · intro x hx
      simp only [hx,dite_true]
      exact (f ⟨x,hx⟩).isLt
    · intro x hx y hy e
      simp only [hx,hy,dite_true]
      exact fun eq => f.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e) (Fin.ext eq)

end OddPack

open SimpleGraph
namespace OddPack

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {S : Set (Fin n)}

/-- Unless the desired packing or coloring exists, retain the removed
triangles in U and at most five final vertices in W. -/
theorem peel (hk : 2 ≤ k) (no : ¬ Blocks G S k) (hard : ¬ Paint G S (3*k-2)) :
    ∃ U W : Set (Fin n), U.ncard + 4 ≤ 3*k-2 ∧ W.ncard ≤ 5 ∧
      Paint G (S \ (U ∪ W)) 2 ∧
      ∀ x ∈ S \ (U ∪ W), ∀ a ∈ W, ∀ b ∈ W, G.Adj x a → G.Adj x b → a = b := by
  induction k, hk using Nat.le_induction generalizing S with
  | base =>
    have tri : Triangle G S := by
      by_contra nt
      exact hard (triangle_free (by decide) no nt)
    have rest : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → G.Adj c a →
        Paint G (S \ {a,b,c}) 2 := by
      intro a ha b hb c hc ab bc ca
      by_contra bad
      exact no (add_block (triple_sub ha hb hc) (triangle_hard ab bc ca) (one_block bad))
    obtain ⟨W,_,size,bip,isolated⟩ := five_core G S tri hard rest
    refine ⟨∅,W,by simp,size,?_⟩
    rw [Set.empty_union]
    exact ⟨bip,isolated⟩
  | succ k hk ih =>
    have tri : Triangle G S := by
      by_contra nt
      exact hard (triangle_free (by omega) no nt)
    obtain ⟨a,ha,b,hb,c,hc,ab,bc,ca⟩ := tri
    let T : Set (Fin n) := {a,b,c}
    have absent : ¬ Blocks G (S \ T) k :=
      fun h => no (add_block (triple_sub ha hb hc) (triangle_hard ab bc ca) h)
    have need : ¬ Paint G (S \ T) (3*k-2) := by
      intro color
      exact hard ((paint_add (paint_triple G a b c) color).more (by omega))
    obtain ⟨U,W,budget,size,bip,isolated⟩ := ih absent need
    have eq : S \ ((T ∪ U) ∪ W) = (S \ T) \ (U ∪ W) := by
      ext x
      simp only [Set.mem_sdiff,Set.mem_union]
      tauto
    refine ⟨T ∪ U,W,?_,size,?_⟩
    · have count : T.ncard ≤ 3 := by
        have card : ({a,b,c} : Finset (Fin n)).card = 3 := by
          simp [ab.ne,ca.ne',bc.ne]
        simpa [T,← Set.ncard_coe_finset] using card.le
      have bound := Set.ncard_union_le T U
      omega
    · rw [eq]
      exact ⟨bip,isolated⟩

theorem critical_pack (hk : 2 ≤ k) (hn : 3*k-1 < n) (G : SimpleGraph (Fin n))
    (chi : G.chromaticNumber = ((3*k-1 : ℕ) : ℕ∞))
    (crit : ∀ H : G.Subgraph, H < ⊤ → H.coe.chromaticNumber < G.chromaticNumber) :
    Pack G Set.univ k := by
  have exactChi : G.chromaticNumber = ((3*k-2+1 : ℕ) : ℕ∞) := by
    rw [show 3*k-2+1 = 3*k-1 by omega]
    exact chi
  obtain ⟨hard,smaller⟩ := critical_paint G exactChi crit
  apply Blocks.pack
  by_contra no
  obtain ⟨U,W,budget,size,bip,isolated⟩ := peel hk no hard
  have bound := Set.ncard_union_le U W
  exact hard (extend_four G Set.univ U W _ budget (smaller _ (by omega)) bip isolated)

end OddPack
