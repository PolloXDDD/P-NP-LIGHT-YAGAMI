import Init

/-!
# Proof of Vagueness axiomatizado

A es la firma de los datos u operaciones posibles. La especificación
solo enumera leyes locales. No contiene una implementación ni exige
que exista alguna. Una ley puede cuantificar sobre todo un dominio.

Debe es un cálculo de derivaciones. Puede exige un modelo testigo.
Las hipótesis adicionales aparecen como argumentos de cada teorema.
-/
namespace PoV
universe u v
structure Especificacion (A : Type u) where
  Indice : Type
  ley : Indice → A → Prop

variable {A : Type u} {B : Type v}
variable {S : Especificacion A} {T : Especificacion B} {P Q : A → Prop}

def satisface (E : Especificacion A) (a : A) := ∀ i, E.ley i a
abbrev Modelo (E : Especificacion A) := {a : A // satisface E a}
def Habitada (E : Especificacion A) := Nonempty (Modelo E)
def Puede (E : Especificacion A) (F : A → Prop) := ∃ m : Modelo E, F m.val

-- Reglas. Se pueden combinar familias de deducciones y usar teoremas
-- locales de Lean. La regla paso no recibe una implementación elegida.
inductive Debe (E : Especificacion A) : (A → Prop) → Prop where
  | supuesto (i : E.Indice) : Debe E (E.ley i)
  | paso {F G : A → Prop} : Debe E F → (∀ a, F a → G a) → Debe E G
  | conj {F G : A → Prop} : Debe E F → Debe E G → Debe E (fun a => F a ∧ G a)
  | todos {I : Type} {F : I → A → Prop} :
      (∀ i, Debe E (F i)) → Debe E (fun a => ∀ i, F i a)

theorem solidez (d : Debe S P) (m : Modelo S) : P m.val := by
  induction d with
  | supuesto i => exact m.property i
  | paso _ f ih => exact f _ ih
  | conj _ _ i j => exact ⟨i,j⟩
  | todos _ ih => exact fun i => ih i

theorem identidad (E : Especificacion A) : Debe E (satisface E) :=
  .todos (F := E.ley) (fun i => .supuesto i)

-- Completitud relativa al razonamiento de Lean sobre la firma.
-- No proporciona un procedimiento de decisión.
theorem completitud (h : ∀ m : Modelo S, P m.val) : Debe S P :=
  .paso (identidad S) (fun a p => h ⟨a,p⟩)

theorem combinar (p : Puede S P) (d : Debe S Q) :
    Puede S (fun a => P a ∧ Q a) := by
  obtain ⟨m,h⟩ := p
  exact ⟨m,h,solidez d m⟩

-- Consistencia deductiva. Se obtiene constructivamente la doble negación
-- de existencia. La existencia positiva se demuestra por separado.
def Consistente (E : Especificacion A) := ¬ Debe E (fun _ => False)

theorem consistencia : Consistente S ↔ ¬ ¬ Habitada S := by
  constructor
  · intro h k
    exact h (completitud (fun m => k ⟨m⟩))
  · intro h d
    exact h (by rintro ⟨m⟩; exact solidez d m)

theorem modelo_consistente (h : Habitada S) : Consistente S :=
  consistencia.mpr (fun k => k h)

theorem modelo_decidible [Decidable (Habitada S)] (h : Consistente S) : Habitada S :=
  of_decide_eq_true (by
    cases e : decide (Habitada S) with
    | true => rfl
    | false => exact (consistencia.mp h (of_decide_eq_false e)).elim)

-- Condición exacta para exportar cualquier conclusión independiente del modelo.
theorem exportacion :
    (∀ R : Prop, Debe S (fun _ => R) → R) ↔ Habitada S := by
  constructor
  · intro h
    exact h _ (completitud (fun m => (show Habitada S from ⟨m⟩)))
  · rintro ⟨m⟩ R d
    exact solidez d m

/- Composición. Se heredan ambas familias de leyes y se añade una ley
   de interfaz. El resultado es otra especificación, apta para anidar. -/
def juntar (E : Especificacion A) (D : Especificacion B) (R : A → B → Prop) :
    Especificacion (A × B) where
  Indice := Sum E.Indice (Sum D.Indice Unit)
  ley
    | .inl i => fun z => E.ley i z.1
    | .inr (.inl j) => fun z => D.ley j z.2
    | .inr (.inr _) => fun z => R z.1 z.2

variable {R : A → B → Prop}

theorem compatibles :
    Habitada (juntar S T R) ↔ ∃ a : Modelo S, ∃ b : Modelo T, R a.val b.val := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,h⟩⟩
    exact ⟨⟨a,fun i => h (.inl i)⟩,⟨b,fun j => h (.inr (.inl j))⟩,
      h (.inr (.inr ()))⟩
  · rintro ⟨a,b,k⟩
    refine ⟨⟨(a.val,b.val),?_⟩⟩
    rintro (i | j | _)
    · exact a.property i
    · exact b.property j
    · exact k

-- Condición suficiente sin elegir una función global de selección.
theorem extension (h : Habitada S)
    (k : ∀ a : Modelo S, ∃ b : Modelo T, R a.val b.val) :
    Habitada (juntar S T R) := by
  obtain ⟨a⟩ := h
  exact compatibles.mpr ⟨a,k a⟩

-- Regla derivada para reutilizar deducciones de las dos partes.
theorem composicion {U : B → Prop} {V : A × B → Prop}
    (p : Debe S P) (q : Debe T U)
    (localmente : ∀ a b, P a → U b → R a b → V (a,b)) :
    Debe (juntar S T R) V := by
  apply completitud
  rintro ⟨⟨a,b⟩,h⟩
  exact localmente a b (solidez p ⟨a,fun i => h (.inl i)⟩)
    (solidez q ⟨b,fun j => h (.inr (.inl j))⟩) (h (.inr (.inr ())))

-- Si cada modelo de la primera parte admite una extensión, añadir la
-- segunda no introduce nuevas consecuencias sobre la primera.
theorem conservadora
    (k : ∀ a : Modelo S, ∃ b : Modelo T, R a.val b.val)
    (d : Debe (juntar S T R) (fun z => P z.1)) : Debe S P := by
  apply completitud
  intro a
  obtain ⟨b,r⟩ := k a
  have h : satisface (juntar S T R) (a.val,b.val) := by
    rintro (i | j | _)
    · exact a.property i
    · exact b.property j
    · exact r
  exact solidez d ⟨_,h⟩

namespace Ejemplos

/- Único supuesto sobre la caja negra f: aplicar f dos veces devuelve
   el argumento. No se especifica el algoritmo ni se exige f = id. -/
def involucion (A : Type u) : Especificacion (A → A) :=
  ⟨Unit,fun _ f => ∀ x, f (f x) = x⟩

theorem inyectiva : Debe (involucion A) (fun f => ∀ x y, f x = f y → x = y) :=
  .paso (.supuesto ()) (fun f h x y e =>
    (h x).symm.trans ((congrArg f e).trans (h y)))

theorem sobreyectiva : Debe (involucion A) (fun f => ∀ y, ∃ x, f x = y) :=
  .paso (.supuesto ()) (fun f h y => ⟨f y,h y⟩)

-- Testigos de existencia separados de las deducciones generales.
def neutro (A : Type u) : Modelo (involucion A) := ⟨id,fun _ _ => rfl⟩
def invertir : Modelo (involucion Bool) :=
  ⟨Bool.not,by intro _ b; cases b <;> rfl⟩

-- Los dos modelos impiden derivar cualquiera de las dos respuestas
-- sobre la imagen de true. Esta independencia es relativa a las leyes.
theorem indeterminacion :
    ¬ Debe (involucion Bool) (fun f => f true = true) ∧
    ¬ Debe (involucion Bool) (fun f => f true ≠ true) :=
  ⟨fun d => Bool.noConfusion (solidez d invertir),
   fun d => solidez d (neutro Bool) rfl⟩

def conmutan (f g : A → A) := ∀ x, f (g x) = g (f x)

-- Criterio necesario y suficiente para la composición funcional.
-- La interfaz aquí es trivial, por lo que la conmutación no se presupone.
theorem criterio :
    Debe (juntar (involucion A) (involucion A) (fun _ _ => True))
      (fun z => (∀ x, z.1 (z.2 (z.1 (z.2 x))) = x) ↔ conmutan z.1 z.2) := by
  refine composicion (.supuesto ()) (.supuesto ()) ?_
  intro f g hf hg _
  constructor
  · intro h x
    have e : g (f (g (g x))) = f (g x) :=
      (hf (g (f (g (g x))))).symm.trans (congrArg f (h (g x)))
    exact e.symm.trans (congrArg (fun y => g (f y)) (hg x))
  · intro h x
    exact (congrArg f (h (g x)).symm).trans ((hf (g (g x))).trans (hg x))

-- Cada involución se puede emparejar con la identidad.
theorem pareja_existe (A : Type u) :
    Habitada (juntar (involucion A) (involucion A) conmutan) :=
  extension ⟨neutro A⟩ (fun _ => ⟨neutro A,fun _ => rfl⟩)

-- Contraejemplo. Dos firmas con modelos por separado, pero la interfaz
-- exige que una misma observación sea igual y distinta a la vez.
def exige (b : Bool) : Especificacion (Bool → Bool) :=
  ⟨Unit,fun _ f => f true = b⟩

theorem incompatibles :
    Habitada (exige true) ∧ Habitada (exige false) ∧
    ¬ Consistente (juntar (exige true) (exige false) (fun f g => f true = g true)) := by
  refine ⟨⟨⟨id,fun _ => rfl⟩⟩,⟨⟨Bool.not,fun _ => rfl⟩⟩,?_⟩
  intro k
  apply k
  exact composicion (.supuesto ()) (.supuesto ())
    (fun _ _ h p e => Bool.noConfusion (h.symm.trans (e.trans p)))

end Ejemplos
end PoV

-- Auditoría de todos los teoremas y modelos concretos.
#print axioms PoV.solidez
#print axioms PoV.identidad
#print axioms PoV.completitud
#print axioms PoV.combinar
#print axioms PoV.consistencia
#print axioms PoV.modelo_consistente
#print axioms PoV.modelo_decidible
#print axioms PoV.exportacion
#print axioms PoV.compatibles
#print axioms PoV.extension
#print axioms PoV.composicion
#print axioms PoV.conservadora
#print axioms PoV.Ejemplos.inyectiva
#print axioms PoV.Ejemplos.sobreyectiva
#print axioms PoV.Ejemplos.neutro
#print axioms PoV.Ejemplos.invertir
#print axioms PoV.Ejemplos.indeterminacion
#print axioms PoV.Ejemplos.criterio
#print axioms PoV.Ejemplos.pareja_existe
#print axioms PoV.Ejemplos.incompatibles
