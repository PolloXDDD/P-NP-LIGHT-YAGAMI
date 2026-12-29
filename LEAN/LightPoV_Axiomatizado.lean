import Init
/- Aplicación en el último espacio de nombres Light.
   Se incluyen los dos archivos previos sin modificar sus reglas. -/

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
/- Archivo autónomo. La aplicación y sus conclusiones están en el último
   espacio de nombres, AuditoriaPoV. Se comparte el núcleo Tautologismo.
   Los comandos de auditoría se ejecutan al compilar el archivo. -/

/-
Guía de lectura · Lean 4.12.0
  Reconstruccion    Predicados, proyecciones y composición por árboles (4, 10, 11).
  Redes             Grado, vecindades y clasificación por tablas (1, 2).
  Sistemas          Gramática, modelos, caminos y ordenaciones (3–6).
  Sistemas.Prueba   Semántica y tamaño (7, 8).
  Sistemas          Códigos, refinamientos, cadenas y certificados (9–12).

Las estructuras declaran los datos y las leyes exigidas. En cada teorema
los parámetros y las premisas son hipótesis y el resultado es la conclusión.
Las tablas clasifican por existencia de una codificación común, sin exigir
una numeración canónica. Las entradas proposicionales son semánticas.
Los programas y códigos se interpretan respecto del lenguaje indicado.
Se usan principios estándar de Init, incluido razonamiento clásico.
-/

/- Reconstrucción mediante restricciones semánticas.
   La equivalencia se expresa punto a punto para evitar principios de
   extensionalidad. Un componente más fino admite menos candidatos. -/
namespace Reconstruccion
universe u v
abbrev Componente (A : Type u) := A → Prop
variable {A : Type u} {B : Type v}

def total : Componente A := fun _ => True
def refina (X Y : Componente A) := ∀ x, X x → Y x
def equiv (X Y : Componente A) := ∀ x, X x ↔ Y x
def inter (X Y : Componente A) : Componente A := fun x => X x ∧ Y x
def existe (X : Componente A) := ∃ x, X x
def unico (X : Componente A) := ∃ x, X x ∧ ∀ z, X z → z = x

section
variable {X Y Z : Componente A}

theorem reflexiva : refina X X := fun _ h => h

theorem transitiva (h : refina X Y) (k : refina Y Z) : refina X Z :=
  fun x hx => k x (h x hx)

theorem equivalencia : equiv X Y ↔ refina X Y ∧ refina Y X :=
  ⟨fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩,
   fun h x => ⟨h.1 x, h.2 x⟩⟩

-- Propiedad universal de la intersección como ínfimo.
theorem infimo : refina Z (inter X Y) ↔ refina Z X ∧ refina Z Y :=
  ⟨fun h => ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩,
   fun h z hz => ⟨h.1 z hz, h.2 z hz⟩⟩

theorem conmutativa : equiv (inter X Y) (inter Y X) :=
  fun _ => ⟨fun h => ⟨h.2,h.1⟩, fun h => ⟨h.2,h.1⟩⟩

theorem idempotente : equiv (inter X X) X :=
  fun _ => ⟨fun h => h.1, fun h => ⟨h,h⟩⟩
end

def conjunto (X : Componente A) (Y : Componente B) (R : A → B → Prop) :
    Componente (A × B) := fun p => X p.1 ∧ Y p.2 ∧ R p.1 p.2

def izq (J : Componente (A × B)) : Componente A := fun x => ∃ y, J (x,y)
def der (J : Componente (A × B)) : Componente B := fun y => ∃ x, J (x,y)

variable {X X' : Componente A} {Y Y' : Componente B} {R : A → B → Prop}
variable {J K : Componente (A × B)}

theorem monotonia (h : refina X X') (k : refina Y Y') :
    refina (conjunto X Y R) (conjunto X' Y' R) :=
  fun _ hp => ⟨h _ hp.1, k _ hp.2.1, hp.2.2⟩

theorem proyecciones_mono (h : refina J K) :
    refina (izq J) (izq K) ∧ refina (der J) (der K) := by
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,h _ hy⟩
  · intro y hy
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,h _ hx⟩

theorem proyectar_refina :
    refina (izq (conjunto X Y R)) X ∧ refina (der (conjunto X Y R)) Y := by
  constructor
  · intro x hx
    obtain ⟨_,h⟩ := hx
    exact h.1
  · intro y hy
    obtain ⟨_,h⟩ := hy
    exact h.2.1

theorem conserva_izq :
    equiv (izq (conjunto X Y R)) X ↔ ∀ x, X x → ∃ y, Y y ∧ R x y := by
  constructor
  · intro h x hx
    obtain ⟨y,hy⟩ := (h x).mpr hx
    exact ⟨y,hy.2⟩
  · intro h x
    refine ⟨proyectar_refina.1 x, ?_⟩
    intro hx
    obtain ⟨y,hy⟩ := h x hx
    exact ⟨y,hx,hy⟩

-- Si se guarda la relación, se recupera exactamente el conjunto.
theorem con_relacion :
    let C := conjunto X Y R
    equiv (conjunto (izq C) (der C) R) C := by
  intro C p
  constructor
  · intro h
    exact ⟨proyectar_refina.1 _ h.1, proyectar_refina.2 _ h.2.1, h.2.2⟩
  · intro h
    exact ⟨⟨p.2,h⟩,⟨p.1,h⟩,h.2.2⟩

-- Sin la relación pueden aparecer combinaciones espurias.
def caja (C : Componente (A × B)) : Componente (A × B) :=
  fun p => izq C p.1 ∧ der C p.2

theorem inclusion : refina J (caja J) :=
  fun p h => ⟨⟨p.2,h⟩,⟨p.1,h⟩⟩

theorem exactitud : equiv (caja J) J ↔
    ∀ x y a b, J (x,y) → J (a,b) → J (x,b) := by
  constructor
  · intro h x y a b hxy hab
    exact (h (x,b)).mp ⟨⟨y,hxy⟩,⟨a,hab⟩⟩
  · intro h p
    refine ⟨?_, inclusion p⟩
    rintro ⟨⟨y,hy⟩,⟨a,ha⟩⟩
    exact h _ _ _ _ hy ha

theorem existencia : existe (conjunto X Y R) ↔ ∃ x, X x ∧ ∃ y, Y y ∧ R x y := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p.1,h.1,p.2,h.2⟩
  · rintro ⟨x,hx,y,hy⟩
    exact ⟨(x,y),hx,hy⟩

-- Recuperación de un par a partir de su primera coordenada.
def funcional (C : Componente (A × B)) :=
  ∀ x y z, C (x,y) → C (x,z) → y = z

theorem recuperacion : funcional J ↔
    ∀ x, izq J x → unico (fun y => J (x,y)) := by
  constructor
  · rintro h x ⟨y,hy⟩
    exact ⟨y,hy,fun z hz => h x z y hz hy⟩
  · intro h x y z hy hz
    obtain ⟨_,_,k⟩ := h x ⟨y,hy⟩
    exact (k y hy).trans (k z hz).symm

theorem unicidad : unico J ↔ unico (izq J) ∧ funcional J := by
  constructor
  · rintro ⟨⟨x,y⟩,h,k⟩
    constructor
    · refine ⟨x,⟨y,h⟩,?_⟩
      rintro a ⟨b,hb⟩
      exact congrArg Prod.fst (k (a,b) hb)
    · intro a b c hb hc
      exact congrArg Prod.snd ((k (a,b) hb).trans (k (a,c) hc).symm)
  · rintro ⟨⟨x,⟨y,hy⟩,k⟩,f⟩
    refine ⟨(x,y),hy,?_⟩
    rintro ⟨a,b⟩ hab
    have e := k a ⟨b,hab⟩
    subst a
    exact congrArg (fun z => (x,z)) (f x b y hab hy)

/- Cada nodo puede relacionar interpretaciones compuestas de tipos distintos.
   El índice conserva la estructura de las tuplas. -/
inductive Plan : Type u → Type (u+1) where
  | hoja {T : Type u} (P : Componente T) : Plan T
  | nodo {S T : Type u} (i : Plan S) (d : Plan T) (r : S → T → Prop) :
      Plan (S × T)

def evaluar : {T : Type u} → Plan T → Componente T
  | _, .hoja P => P
  | _, .nodo i d r => conjunto (evaluar i) (evaluar d) r

def hojas : {T : Type u} → Plan T → Componente T
  | _, .hoja P => P
  | _, .nodo i d _ => fun p => hojas i p.1 ∧ hojas d p.2

def enlaces : {T : Type u} → Plan T → Componente T
  | _, .hoja _ => total
  | _, .nodo i d r => fun p => enlaces i p.1 ∧ enlaces d p.2 ∧ r p.1 p.2

-- Corrección y completitud para cualquier profundidad finita.
theorem composicion (t : Plan A) :
    equiv (evaluar t) (inter (hojas t) (enlaces t)) := by
  induction t with
  | hoja P => exact fun _ => ⟨fun h => ⟨h,trivial⟩, fun h => h.1⟩
  | nodo i d r hi hd =>
    intro p
    constructor
    · intro h
      have a := (hi p.1).mp h.1
      have b := (hd p.2).mp h.2.1
      exact ⟨⟨a.1,b.1⟩,a.2,b.2,h.2.2⟩
    · intro h
      exact ⟨(hi _).mpr ⟨h.1.1,h.2.1⟩,
             (hd _).mpr ⟨h.1.2,h.2.2.1⟩,h.2.2.2⟩

namespace Ejemplos

def diagonal : Componente (Bool × Bool) := conjunto total total Eq
def opuestos : Componente (Bool × Bool) := conjunto total total (fun x y => x ≠ y)

theorem misma_imagen :
    equiv (izq diagonal) (izq opuestos) ∧
    equiv (der diagonal) (der opuestos) ∧ ¬ equiv diagonal opuestos := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact ⟨fun _ => ⟨!x,trivial,trivial,by cases x <;> decide⟩,
           fun _ => ⟨x,trivial,trivial,rfl⟩⟩
  · intro y
    exact ⟨fun _ => ⟨!y,trivial,trivial,by cases y <;> decide⟩,
           fun _ => ⟨y,trivial,trivial,rfl⟩⟩
  · intro h
    exact ((h (true,true)).mp ⟨trivial,trivial,rfl⟩).2.2 rfl

theorem par_espurio : caja diagonal (true,false) ∧ ¬ diagonal (true,false) :=
  ⟨⟨⟨true,trivial,trivial,rfl⟩,⟨false,trivial,trivial,rfl⟩⟩,
   fun h => Bool.noConfusion h.2.2⟩

-- Cada entrada determina la salida, pero hay dos pares posibles.
theorem local_sin_global : funcional diagonal ∧ ¬ unico diagonal := by
  refine ⟨fun _ _ _ h k => h.2.2.symm.trans k.2.2, ?_⟩
  rintro ⟨_,_,k⟩
  have e := (k (true,true) ⟨trivial,trivial,rfl⟩).trans
    (k (false,false) ⟨trivial,trivial,rfl⟩).symm
  exact Bool.noConfusion (congrArg Prod.fst e)

theorem incompatibles :
    ¬ existe (conjunto (fun x => x = true) (fun y => y = false) Eq) := by
  rintro ⟨_,a,b,c⟩
  exact Bool.noConfusion (a.symm.trans (c.trans b))

def cadena : Plan ((Nat × Nat) × Nat) :=
  .nodo (.nodo (.hoja (fun x => x = 2)) (.hoja total)
    (fun x y => y = x + 1)) (.hoja total) (fun p z => z = p.1 + p.2)

theorem cadena_unica : unico (evaluar cadena) := by
  refine ⟨((2,3),5),⟨⟨rfl,trivial,rfl⟩,trivial,rfl⟩,?_⟩
  rintro ⟨⟨x,y⟩,z⟩ h
  change (x = 2 ∧ True ∧ y = x + 1) ∧ True ∧ z = x + y at h
  obtain ⟨⟨rfl,_,rfl⟩,_,rfl⟩ := h
  rfl

end Ejemplos
end Reconstruccion

namespace Redes
/- 1–2. Grafos simples no dirigidos. none indica ausencia de arista.
   La última hipótesis da puertos con relleno (el propio vértice).
   Se deduce la cota de dos salidas tras entrar por una arista.
   No se supone finitud del grafo ni ausencia de ciclos. -/
structure Red (V : Type) where
  lado : V → Bool
  signo : V → V → Option Bool
  sim : ∀ x y, signo x y = signo y x
  bip : ∀ x y, signo x y ≠ none → lado x ≠ lado y
  tres : ∀ x, ∃ a b c, ∀ y, signo x y ≠ none → y = a ∨ y = b ∨ y = c
variable {V W : Type} (G : Red V)
def inc (x y : V) := G.signo x y ≠ none

theorem dos (p x : V) (e : inc G p x) :
    ∃ a b, ∀ y, inc G x y → y ≠ p → y = a ∨ y = b := by
  obtain ⟨a,b,c,k⟩ := G.tres x
  have h : inc G x p := by unfold inc; rw [G.sim]; exact e
  rcases k p h with rfl | rfl | rfl
  · exact ⟨b,c,fun y f d => (k y f).resolve_left d⟩
  · refine ⟨a,c,?_⟩
    intro y f d
    rcases k y f with u | u | u
    · exact .inl u
    · exact (d u).elim
    · exact .inr u
  · refine ⟨a,b,?_⟩
    intro y f d
    rcases k y f with u | u | u
    · exact .inl u
    · exact .inr u
    · exact (d u).elim

theorem sin_lazos (x : V) : ¬ inc G x x := fun h => G.bip x x h rfl

def bola : Nat → V → V → Prop
  | 0, x, z => z = x
  | n+1, x, z => z = x ∨ ∃ y, inc G x y ∧ bola n y z

-- Una cobertura de tamaño k implica cardinalidad ≤ k incluso con repeticiones.
def cubre (P : V → Prop) (k : Nat) :=
  ∃ l : List V, l.length = k ∧ ∀ z, P z → z ∈ l

-- Rama sin retorno inmediato. Los puertos libres se rellenan con la raíz.
def rama : Nat → V → V → V → Prop
  | 0, _, x, z => z = x
  | n+1, p, x, z => z = x ∨ ∃ y, inc G x y ∧ y ≠ p ∧ rama n x y z

theorem extender (n : Nat) (p x z : V) :
    rama G n p x z → rama G (n+1) p x z := by
  induction n generalizing p x with
  | zero => exact fun h => Or.inl h
  | succ n ih =>
    rintro (h | ⟨y,e,d,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y,e,d,ih x y h⟩

theorem crece (n : Nat) (x z : V) : bola G n x z → bola G (n+1) x z := by
  induction n generalizing x with
  | zero => exact fun h => Or.inl h
  | succ n ih =>
    rintro (h | ⟨y,e,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y,e,ih y h⟩

-- Un paseo que vuelve al padre puede acortarse en dos pasos.
theorem recorte (n : Nat) (p x z : V) (h : bola G (n+1) x z) :
    rama G (n+1) p x z ∨ bola G n p z := by
  induction n generalizing p x with
  | zero =>
    rcases h with h | ⟨y,e,h⟩
    · exact Or.inl (Or.inl h)
    by_cases d : y = p
    · exact Or.inr (d ▸ h : bola G _ p z)
    exact Or.inl (Or.inr ⟨y,e,d,h⟩)
  | succ n ih =>
    rcases h with h | ⟨y,e,h⟩
    · exact Or.inl (Or.inl h)
    by_cases d : y = p
    · exact Or.inr (d ▸ h : bola G _ p z)
    rcases ih x y h with k | k
    · exact Or.inl (Or.inr ⟨y,e,d,k⟩)
    rcases ih p x (crece G n x z k) with a | a
    · exact Or.inl (extender G _ _ _ _ a)
    · exact Or.inr (crece G n p z a)

theorem reducir (n : Nat) (x z : V) : bola G n x z → rama G n x x z := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro h
    rcases recorte G n x x z h with a | a
    · exact a
    · exact extender G n x x z (ih a)

def cap : Nat → Nat
  | 0 => 1
  | n+1 => 1 + cap n + cap n

theorem potencia (n : Nat) : cap n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cap, Nat.pow_succ _ (n+1), ← ih]; omega

theorem cubrir_rama (n : Nat) (p x : V) :
    cubre (fun z => inc G p x ∧ rama G n p x z) (cap n) := by
  induction n generalizing p x with
  | zero => exact ⟨[x],rfl,fun z h => List.mem_singleton.mpr h.2⟩
  | succ n ih =>
    by_cases e : inc G p x
    · obtain ⟨a,b,k⟩ := dos G p x e
      obtain ⟨l,hl,fl⟩ := ih x a
      obtain ⟨m,hm,fm⟩ := ih x b
      refine ⟨x :: (l ++ m), by rw [List.length_cons,List.length_append,hl,hm,cap]; omega,?_⟩
      rintro z ⟨_,h | ⟨y,f,d,h⟩⟩
      · exact List.mem_cons.mpr (.inl h)
      apply List.mem_cons.mpr
      right
      apply List.mem_append.mpr
      rcases k y f d with rfl | rfl
      · exact .inl (fl z ⟨f,h⟩)
      · exact .inr (fm z ⟨f,h⟩)
    · exact ⟨List.replicate (cap (n+1)) x,List.length_replicate _ _,fun _ h => (e h.1).elim⟩

theorem cota (r : Nat) (x : V) : cubre (bola G r x) (3 * 2^r - 2) := by
  cases r with
  | zero => exact ⟨[x],rfl,fun _ h => List.mem_singleton.mpr h⟩
  | succ n =>
    obtain ⟨a,b,c,k⟩ := G.tres x
    obtain ⟨l,hl,fl⟩ := cubrir_rama G n x a
    obtain ⟨m,hm,fm⟩ := cubrir_rama G n x b
    obtain ⟨t,ht,ft⟩ := cubrir_rama G n x c
    refine ⟨x :: (l ++ (m ++ t)),?_,?_⟩
    · rw [List.length_cons,List.length_append,List.length_append,hl,hm,ht,← potencia]
      omega
    intro z hz
    apply List.mem_cons.mpr
    rcases reducir G _ _ _ hz with h | ⟨y,e,_,h⟩
    · exact .inl h
    right
    rw [List.mem_append,List.mem_append]
    rcases k y e with rfl | rfl | rfl
    · exact .inl (fl z ⟨e,h⟩)
    · exact .inr (.inl (fm z ⟨e,h⟩))
    · exact .inr (.inr (ft z ⟨e,h⟩))

theorem longitud (l m : List V) (nd : l.Nodup) (sub : ∀ a, a ∈ l → a ∈ m) :
    l.length ≤ m.length := by
  letI : DecidableEq V := Classical.typeDecidableEq V
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨fuera,resto⟩ := List.nodup_cons.mp nd
    have h := sub a (List.mem_cons.mpr (.inl rfl))
    have k : l.length ≤ (m.erase a).length := by
      apply ih _ resto
      intro b hb
      have d : b ≠ a := by intro e; subst b; exact fuera hb
      exact (List.mem_erase_of_ne d).mpr (sub b (List.mem_cons.mpr (.inr hb)))
    rw [List.length_erase_of_mem h] at k
    have pos : m ≠ [] := by intro e; subst m; contradiction
    have := List.length_pos.mpr pos
    rw [List.length_cons]
    omega

theorem vertices (r : Nat) (x : V) (l : List V) (nd : l.Nodup)
    (dentro : ∀ a, a ∈ l → bola G r x a) : l.length ≤ 3 * 2^r - 2 := by
  obtain ⟨m,h,k⟩ := cota G r x
  rw [← h]
  exact longitud l m nd (fun a ha => k a (dentro a ha))

/- Isomorfismo relacional entre las bolas inducidas. La equivalencia de
   igualdades garantiza funcionalidad e inyectividad en ambas direcciones. -/
structure Iso (H : Red W) (r : Nat) (x : V) (y : W) (F : V → W → Prop) : Prop where
  raiz : F x y
  ida : ∀ a, bola G r x a → ∃ b, F a b
  vuelta : ∀ b, bola H r y b → ∃ a, F a b
  dentro : ∀ a b, F a b → bola G r x a ∧ bola H r y b
  igual : ∀ a b c d, F a b → F c d → (a = c ↔ b = d)
  color : ∀ a b, F a b → G.lado a = H.lado b
  arco : ∀ a b c d, F a b → F c d → G.signo a c = H.signo b d

-- Tabla finita de posiciones. Se permiten posiciones repetidas o inactivas.
structure Tabla (n : Nat) where
  activa : Fin n → Prop
  centro : Fin n → Prop
  misma : Fin n → Fin n → Prop
  lado : Fin n → Bool
  signo : Fin n → Fin n → Option Bool

structure Realiza (r : Nat) (x : V) {n : Nat} (T : Tabla n)
    (E : Fin n → V → Prop) : Prop where
  cub : ∀ a, bola G r x a → ∃ i, E i a
  rango : ∀ i a, E i a → bola G r x a
  act : ∀ i, T.activa i ↔ ∃ a, E i a
  cen : ∀ i a, E i a → (T.centro i ↔ a = x)
  eqv : ∀ i j a b, E i a → E j b → (T.misma i j ↔ a = b)
  col : ∀ i a, E i a → T.lado i = G.lado a
  sig : ∀ i j a b, E i a → E j b → T.signo i j = G.signo a b

theorem tabla (r : Nat) (x : V) :
    ∃ (T : Tabla (3*2^r-2)), ∃ E, Realiza G r x T E := by
  obtain ⟨l,h,k⟩ := cota G r x
  generalize 3*2^r-2 = n at *
  subst n
  refine ⟨⟨fun i => bola G r x (l.get i),fun i => l.get i = x,
    fun i j => l.get i = l.get j,fun i => G.lado (l.get i),
    fun i j => G.signo (l.get i) (l.get j)⟩,
    fun i a => bola G r x a ∧ l.get i = a,?_⟩
  constructor
  · intro a ha
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (k a ha)
    exact ⟨i,ha,hi⟩
  · exact fun _ _ h => h.1
  · exact fun i => ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨a,h,rfl⟩; exact h⟩
  · rintro i a ⟨_,rfl⟩; exact Iff.rfl
  · rintro i j a b ⟨_,rfl⟩ ⟨_,rfl⟩; exact Iff.rfl
  · exact fun _ _ h => congrArg G.lado h.2
  · rintro i j a b ⟨_,rfl⟩ ⟨_,rfl⟩; rfl

theorem clasificacion (H : Red W) (r : Nat) (x : V) (y : W) :
    (∃ F, Iso G H r x y F) ↔
    ∃ (T : Tabla (3*2^r-2)), ∃ E D, Realiza G r x T E ∧ Realiza H r y T D := by
  constructor
  · rintro ⟨F,f⟩
    obtain ⟨T,E,e⟩ := tabla G r x
    refine ⟨T,E,fun i b => ∃ a, E i a ∧ F a b,e,?_⟩
    constructor
    · intro b hb
      obtain ⟨a,p⟩ := f.vuelta b hb
      obtain ⟨i,q⟩ := e.cub a (f.dentro _ _ p).1
      exact ⟨i,a,q,p⟩
    · rintro i b ⟨a,_,p⟩; exact (f.dentro _ _ p).2
    · intro i
      rw [e.act]
      constructor
      · rintro ⟨a,q⟩
        obtain ⟨b,p⟩ := f.ida a (e.rango _ _ q)
        exact ⟨b,a,q,p⟩
      · rintro ⟨b,a,q,_⟩; exact ⟨a,q⟩
    · rintro i b ⟨a,q,p⟩
      exact (e.cen _ _ q).trans (f.igual _ _ _ _ p f.raiz)
    · rintro i j b d ⟨a,q,p⟩ ⟨c,s,t⟩
      exact (e.eqv _ _ _ _ q s).trans (f.igual _ _ _ _ p t)
    · rintro i b ⟨a,q,p⟩; exact (e.col _ _ q).trans (f.color _ _ p)
    · rintro i j b d ⟨a,q,p⟩ ⟨c,s,t⟩
      exact (e.sig _ _ _ _ q s).trans (f.arco _ _ _ _ p t)
  · rintro ⟨T,E,D,e,d⟩
    refine ⟨fun a b => ∃ i, E i a ∧ D i b,?_⟩
    constructor
    · have h : bola G r x x := by cases r with
        | zero => rfl
        | succ => exact .inl rfl
      obtain ⟨i,q⟩ := e.cub x h
      obtain ⟨b,p⟩ := (d.act i).mp ((e.act i).mpr ⟨x,q⟩)
      have hb := (d.cen _ _ p).mp ((e.cen _ _ q).mpr rfl)
      exact ⟨i,q,hb ▸ p⟩
    · intro a ha
      obtain ⟨i,q⟩ := e.cub a ha
      obtain ⟨b,p⟩ := (d.act i).mp ((e.act i).mpr ⟨a,q⟩)
      exact ⟨b,i,q,p⟩
    · intro b hb
      obtain ⟨i,p⟩ := d.cub b hb
      obtain ⟨a,q⟩ := (e.act i).mp ((d.act i).mpr ⟨b,p⟩)
      exact ⟨a,i,q,p⟩
    · rintro a b ⟨i,q,p⟩; exact ⟨e.rango _ _ q,d.rango _ _ p⟩
    · rintro a b c u ⟨i,q,p⟩ ⟨j,s,t⟩
      exact (e.eqv _ _ _ _ q s).symm.trans (d.eqv _ _ _ _ p t)
    · rintro a b ⟨i,q,p⟩; exact (e.col _ _ q).symm.trans (d.col _ _ p)
    · rintro a b c u ⟨i,q,p⟩ ⟨j,s,t⟩
      exact (e.sig _ _ _ _ q s).symm.trans (d.sig _ _ _ _ p t)

def par (s : Bool) : Red Bool where
  lado := id
  signo a b := if a = b then none else some s
  sim := by intro a b; cases a <;> cases b <;> rfl
  bip := by intro a b h k; change a = b at k; subst b; exact h (if_pos rfl)
  tres := by intro x; exact ⟨true,false,x,by intro y _; cases y <;> simp⟩

theorem signo_importa : ¬ ∃ F, Iso (par true) (par false) 1 false false F := by
  rintro ⟨F,f⟩
  obtain ⟨b,h⟩ := f.ida true (.inr ⟨true,by intro h; contradiction,rfl⟩)
  have k := f.arco _ _ _ _ f.raiz h
  cases b <;> contradiction
end Redes

namespace Sistemas
open Reconstruccion
variable {A B V : Type}

/- 3–5. Una instancia asigna un esquema a cada nodo. El esquema admite
   un par entrada/salida y los enlaces conectan salidas con entradas.
   Solo el catálogo de esquemas debe ser finito. -/
structure Gramatica (A : Type) where
  numero : Nat
  regla : Fin numero → A → A → Prop
  entrada : Fin numero → Componente A
  salida : Fin numero → Componente A

def produccion (g : Gramatica A) (i : Fin g.numero) :=
  conjunto (g.entrada i) (g.salida i) (g.regla i)

theorem maximal (g : Gramatica A) (i : Fin g.numero) (P : Componente (A × A)) :
    refina P (produccion g i) ↔
    ∀ x y, P (x,y) → g.entrada i x ∧ g.salida i y ∧ g.regla i x y :=
  ⟨fun h x y => h (x,y),fun h p => h p.1 p.2⟩

structure Instancia (V A : Type) where
  g : Gramatica A
  tipo : V → Fin g.numero
  dep : V → V → Prop
  enlace : V → V → A → A → Prop
  ley : (V → A × A) → Prop

def locales (S : Instancia V A) (f : V → A × A) :=
  (∀ v, produccion S.g (S.tipo v) (f v)) ∧
  ∀ v w, S.dep v w → S.enlace v w (f v).2 (f w).1

def modelos (S : Instancia V A) := inter (locales S) S.ley

theorem global_local (S : Instancia V A) : refina (modelos S) (locales S) :=
  fun _ h => h.1

def copia : Gramatica Bool :=
  ⟨1,fun _ => Eq,fun _ => total,fun _ => total⟩

def conflicto : Instancia Bool Bool :=
  ⟨copia,fun _ => ⟨0,by decide⟩,fun x y => x = false ∧ y = true,
    fun _ _ => Eq,fun f => (f false).1 ≠ (f true).2⟩

theorem local_insuficiente : existe (locales conflicto) ∧ ¬ existe (modelos conflicto) := by
  refine ⟨⟨fun _ => (true,true),fun _ => ⟨trivial,trivial,rfl⟩,fun _ _ _ => rfl⟩,?_⟩
  rintro ⟨f,⟨h,k⟩,d⟩
  have e : (f false).2 = (f true).1 := k false true ⟨rfl,rfl⟩
  exact d (((h false).2.2.trans e).trans (h true).2.2)

/- 6. Caminos de longitud positiva. El cierre reflexivo es un orden
   parcial bajo aciclicidad. Una ordenación asigna posiciones distintas. -/
inductive Camino (E : V → V → Prop) : V → V → Prop where
  | paso {x y} : E x y → Camino E x y
  | mas {x y z} : Camino E x y → E y z → Camino E x z

variable {E : V → V → Prop} {x y z : V}
def aciclico (D : V → V → Prop) := ∀ a, ¬ Camino D a a
def antes (D : V → V → Prop) (a b : V) := a = b ∨ Camino D a b

structure Parcial (R : V → V → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ a b c, R a b → R b c → R a c
  anti : ∀ a b, R a b → R b a → a = b

theorem concatenar (h : Camino E x y) (k : Camino E y z) : Camino E x z := by
  induction k with
  | paso e => exact .mas h e
  | mas _ e ih => exact .mas ih e

theorem orden (h : aciclico E) : Parcial (antes E) := by
  constructor
  · exact fun _ => .inl rfl
  · rintro a b c (rfl | p) q
    · exact q
    rcases q with rfl | q
    · exact .inr p
    exact .inr (concatenar p q)
  · rintro a b (e | p) (f | q)
    · exact e
    · exact e
    · exact f.symm
    · exact (h a (concatenar p q)).elim

def topo (D : V → V → Prop) (t : V → Nat) :=
  (∀ a b, t a = t b → a = b) ∧ ∀ a b, D a b → t a < t b

theorem ascenso {t : V → Nat} (h : topo E t) (p : Camino E x y) : t x < t y := by
  induction p with
  | paso e => exact h.2 _ _ e
  | mas _ e ih => exact Nat.lt_trans ih (h.2 _ _ e)

theorem sin_ciclos {t : V → Nat} (h : topo E t) : aciclico E :=
  fun _ p => Nat.lt_irrefl _ (ascenso h p)

def cuenta (p : V → Bool) : List V → Nat
  | [] => 0
  | a::l => (if p a then 1 else 0) + cuenta p l

theorem cuenta_mono (p q : V → Bool) (h : ∀ a, p a = true → q a = true)
    (l : List V) : cuenta p l ≤ cuenta q l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [cuenta,cuenta]
    apply Nat.add_le_add _ ih
    by_cases k : p a = true
    · rw [if_pos k,if_pos (h a k)]; exact Nat.le_refl _
    · rw [if_neg k]; exact Nat.zero_le _

theorem cuenta_lt (p q : V → Bool) (h : ∀ a, p a = true → q a = true)
    (l : List V) (m : x ∈ l) (d : p x ≠ true) (s : q x = true) :
    cuenta p l < cuenta q l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [cuenta,cuenta]
    rcases List.mem_cons.mp m with rfl | m
    · rw [if_neg d,if_pos s]
      have := cuenta_mono p q h l
      omega
    · have k := ih m
      by_cases u : p a = true
      · rw [if_pos u,if_pos (h a u)]; omega
      · rw [if_neg u]; omega

-- Se cuentan predecesores y se desempata usando el índice finito.
theorem topologica {n : Nat} {D : Fin n → Fin n → Prop}
    (l : List (Fin n)) (todo : ∀ i, i ∈ l)
    (test : Fin n → Fin n → Bool)
    (correcto : ∀ a b, test a b = true ↔ Camino D a b) :
    aciclico D ↔ ∃ t, topo D t := by
  refine ⟨?_,by rintro ⟨t,h⟩; exact sin_ciclos h⟩
  intro h
  let c := fun b => cuenta (fun a => test a b) l
  have salto : ∀ a b : Fin n, c a < c b → c a * n + a.val < c b * n + b.val := by
    intro a b k
    have u := Nat.mul_le_mul_right n k
    rw [Nat.succ_mul] at u
    omega
  refine ⟨fun a => c a * n + a.val,?_,?_⟩
  · intro a b e
    change c a * n + a.val = c b * n + b.val at e
    rcases Nat.lt_trichotomy (c a) (c b) with k | k | k
    · exact (Nat.ne_of_lt (salto a b k) e).elim
    · rw [k] at e; exact Fin.ext (Nat.add_left_cancel e)
    · exact (Nat.ne_of_lt (salto b a k) e.symm).elim
  · intro a b e
    apply salto
    exact cuenta_lt (fun i => test i a) (fun i => test i b)
      (fun i p => (correcto i b).mpr (.mas ((correcto i a).mp p) e))
      l (todo a) (fun p => h a ((correcto a a).mp p)) ((correcto a b).mpr (.paso e))

theorem bucle : Parcial (antes (fun _ _ : Unit => True)) ∧
    ¬ aciclico (fun _ _ : Unit => True) :=
  ⟨⟨fun _ => .inl rfl,fun _ _ _ _ _ => .inr (.paso trivial),
    by intro a b _ _; cases a; cases b; rfl⟩,fun h => h () (.paso trivial)⟩

/- 7–8. Árboles de inferencias binarias y reiteraciones de una conclusión.
   La solidez de cada regla es una hipótesis semántica independiente. -/
inductive Prueba (A : Type) where
  | base (a : A)
  | reiterar (p : Prueba A)
  | unir (a : A) (p q : Prueba A)

namespace Prueba
def fin : Prueba A → A
  | .base a => a
  | .reiterar p => fin p
  | .unir a _ _ => a

def valida (H : A → Prop) (R : A → A → A → Prop) : Prueba A → Prop
  | .base a => H a
  | .reiterar p => valida H R p
  | .unir a p q => valida H R p ∧ valida H R q ∧ R p.fin q.fin a

def limpiar : Prueba A → Prueba A
  | .base a => .base a
  | .reiterar p => limpiar p
  | .unir a p q => .unir a (limpiar p) (limpiar q)

def tam : Prueba A → Nat
  | .base _ => 1
  | .reiterar p => tam p + 1
  | .unir _ p q => tam p + tam q + 1

def rep : Prueba A → Nat
  | .base _ => 0
  | .reiterar p => rep p + 1
  | .unir _ p q => rep p + rep q

theorem conclusion (p : Prueba A) : p.limpiar.fin = p.fin := by
  induction p with
  | base => rfl
  | reiterar _ ih => exact ih
  | unir => rfl

theorem preserva (H : A → Prop) (R : A → A → A → Prop) (p : Prueba A) :
    valida H R p.limpiar ↔ valida H R p := by
  induction p with
  | base => exact Iff.rfl
  | reiterar _ ih => exact ih
  | unir a p q i j => rw [limpiar,valida,valida,i,j,conclusion,conclusion]

theorem semantica {H S : A → Prop} {R : A → A → A → Prop}
    (baseSolida : ∀ a, H a → S a)
    (reglaSolida : ∀ a b c, S a → S b → R a b c → S c)
    (p : Prueba A) (h : valida H R p) : S p.limpiar.fin := by
  rw [conclusion]
  induction p with
  | base a => exact baseSolida a h
  | reiterar _ ih => exact ih h
  | unir a p q i j => exact reglaSolida _ _ _ (i h.1) (j h.2.1) h.2.2

theorem balance (p : Prueba A) : p.limpiar.tam + p.rep = p.tam := by
  induction p with
  | base => rfl
  | reiterar p ih => rw [limpiar,rep,tam]; omega
  | unir a p q i j => rw [limpiar,tam,tam,rep]; omega

theorem reduccion (p : Prueba A) : p.limpiar.tam < p.tam ↔ 0 < p.rep := by
  have := balance p
  omega

theorem crecer (H : A → Prop) (R : A → A → A → Prop) (p : Prueba A) :
    (valida H R p.reiterar ↔ valida H R p) ∧ p.reiterar.fin = p.fin ∧
    p.tam < p.reiterar.tam := ⟨Iff.rfl,rfl,Nat.lt_succ_self _⟩

theorem ejemplo : (reiterar (base true)).limpiar.tam = 1 ∧
    (reiterar (base true)).tam = 2 := ⟨rfl,rfl⟩
end Prueba

/- 9–10. Representar un conjunto exige un código de predicado.
   Construir un objeto exige un programa permitido que entregue un testigo.
   Constructor vive en Type y contiene datos. La mera posibilidad vive en Prop. -/
def representable {C : Type} (leer : C → A → Prop) (P : Componente A) :=
  ∃ c, equiv (leer c) P

structure Constructor {C : Type} (ejecutar : C → A) (P : Componente A) where
  codigo : C
  correcto : P (ejecutar codigo)

def construible {C : Type} (ejecutar : C → A) (P : Componente A) :=
  Nonempty (Constructor ejecutar P)

theorem construir_existe {C : Type} {f : C → A} {P : Componente A}
    (h : construible f P) : existe P := by
  obtain ⟨c⟩ := h
  exact ⟨f c.codigo,c.correcto⟩

theorem completo {C : Type} (f : C → A) (h : ∀ a, ∃ c, f c = a)
    (P : Componente A) : construible f P ↔ existe P := by
  refine ⟨construir_existe,?_⟩
  rintro ⟨a,ha⟩
  obtain ⟨c,rfl⟩ := h a
  exact ⟨⟨c,ha⟩⟩

theorem solo_falso :
    unico (fun b : Bool => b = true) ∧
    ¬ construible (fun _ : Unit => false) (fun b => b = true) ∧
    ¬ representable (fun _ : Unit => (total : Componente Bool)) (fun b => b = true) := by
  refine ⟨⟨true,rfl,fun _ h => h⟩,?_,?_⟩
  · rintro ⟨c⟩; exact Bool.noConfusion c.correcto
  · rintro ⟨_,h⟩; exact Bool.noConfusion ((h false).mp trivial)

theorem codigo_vacio :
    representable (fun _ : Unit => fun _ : Bool => False) (fun _ => False) ∧
    ¬ existe (fun _ : Bool => False) :=
  ⟨⟨(),fun _ => Iff.rfl⟩,by rintro ⟨_,h⟩; exact h⟩

theorem varios : construible id (total : Componente Bool) ∧
    ¬ unico (total : Componente Bool) := by
  refine ⟨⟨⟨true,trivial⟩⟩,?_⟩
  rintro ⟨_,_,h⟩
  exact Bool.noConfusion ((h true trivial).trans (h false trivial).symm)

theorem no_vacio (P Q : Componente A) :
    existe (inter P Q) ↔ ∃ a, P a ∧ Q a := Iff.rfl

theorem refinar_unico {P Q : Componente A} {a : A}
    (ha : P a) (hu : ∀ b, P b → b = a) :
    existe (inter P Q) ↔ Q a := by
  constructor
  · rintro ⟨b,p,q⟩; exact hu b p ▸ q
  · exact fun q => ⟨a,ha,q⟩

theorem disjuntos :
    existe (fun b => b = true) ∧ existe (fun b => b = false) ∧
    ¬ existe (inter (fun b => b = true) (fun b => b = false)) := by
  refine ⟨⟨true,rfl⟩,⟨false,rfl⟩,?_⟩
  rintro ⟨b,p,q⟩
  exact Bool.noConfusion (p.symm.trans q)

/- 11. La composición existencial olvida los estados intermedios. -/
def comp {C : Type} (R : A → B → Prop) (S : B → C → Prop) (a : A) (c : C) :=
  ∃ b, R a b ∧ S b c

theorem asociativa {C D : Type} (R : A → B → Prop) (S : B → C → Prop)
    (T : C → D → Prop) (a : A) (d : D) :
    comp (comp R S) T a d ↔ comp R (comp S T) a d := by
  constructor
  · rintro ⟨c,⟨b,h,k⟩,t⟩; exact ⟨b,h,c,k,t⟩
  · rintro ⟨b,h,c,k,t⟩; exact ⟨c,⟨b,h,k⟩,t⟩

def cadena : List (A → A → Prop) → A → A → Prop
  | [] => Eq
  | r::rs => comp r (cadena rs)

theorem separar (l m : List (A → A → Prop)) (a b : A) :
    cadena (l ++ m) a b ↔ comp (cadena l) (cadena m) a b := by
  induction l generalizing a with
  | nil =>
    constructor
    · exact fun h => ⟨a,rfl,h⟩
    · rintro ⟨c,e,h⟩; change a = c at e; subst c; exact h
  | cons r l ih =>
    change comp r (cadena (l ++ m)) a b ↔ comp (comp r (cadena l)) (cadena m) a b
    rw [asociativa]
    constructor
    · rintro ⟨c,h,k⟩; exact ⟨c,h,(ih c).mp k⟩
    · rintro ⟨c,h,k⟩; exact ⟨c,h,(ih c).mpr k⟩

theorem intermedio_unico (R S : A → A → Prop) (a b : A)
    (h : comp R S a b) (f : ∀ x y, R a x → R a y → x = y) :
    unico (fun x => R a x ∧ S x b) := by
  obtain ⟨x,p,q⟩ := h
  exact ⟨x,⟨p,q⟩,fun y k => f y x k.1 p⟩

theorem perdida : comp (fun _ _ : Bool => True) (fun _ _ : Bool => True) true false ∧
    ¬ unico (fun _ : Bool => True ∧ True) := by
  refine ⟨⟨false,trivial,trivial⟩,?_⟩
  rintro ⟨_,_,h⟩
  exact Bool.noConfusion ((h true ⟨trivial,trivial⟩).trans (h false ⟨trivial,trivial⟩).symm)

/- 12. Se distingue un verificador de certificados de un decisor total.
   La búsqueda devuelve la respuesta y el número de llamadas al verificador.
   El coste interno de cada llamada queda fuera de esta medida. -/
def certificado (v : A → B → Bool) (a : A) := ∃ b, v a b = true
def decideBien (P : A → Prop) (d : A → Bool) := ∀ a, d a = true ↔ P a

def buscar (v : B → Bool) : List B → Bool × Nat
  | [] => (false,0)
  | b::l => if v b then (true,1) else
      let t := buscar v l
      (t.1,t.2 + 1)

theorem busqueda (v : B → Bool) (l : List B) :
    (buscar v l).1 = true ↔ ∃ b, b ∈ l ∧ v b = true := by
  induction l with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨_,h,_⟩; contradiction
  | cons b l ih =>
    rw [buscar]
    by_cases e : v b = true
    · rw [if_pos e]
      exact ⟨fun _ => ⟨b,List.mem_cons.mpr (.inl rfl),e⟩,fun _ => rfl⟩
    · rw [if_neg e]
      constructor
      · intro h
        obtain ⟨c,m,k⟩ := ih.mp h
        exact ⟨c,List.mem_cons.mpr (.inr m),k⟩
      · rintro ⟨c,m,k⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact (e k).elim
        exact ih.mpr ⟨c,m,k⟩

theorem coste (v : B → Bool) (l : List B) : (buscar v l).2 ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    rw [buscar,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

theorem enumeracion (v : A → B → Bool) (candidatos : A → List B)
    (cobertura : ∀ a, certificado v a → ∃ b, b ∈ candidatos a ∧ v a b = true) :
    decideBien (certificado v) (fun a => (buscar (v a) (candidatos a)).1) := by
  intro a
  rw [busqueda]
  refine ⟨?_,cobertura a⟩
  rintro ⟨b,_,h⟩; exact ⟨b,h⟩

theorem coste_arbitrario (n : Nat) :
    buscar id (List.replicate n false ++ [true]) = (true,n+1) ∧
    buscar id (true :: List.replicate n false) = (true,1) := by
  constructor
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,buscar,if_neg (by decide),ih]
  · rfl

/- Modelo abstracto de ejecución acotada. corre e x t indica que el
   programa e se detuvo en la entrada x en a lo sumo t pasos.
   La hipótesis de compilación solo pide realizar el complemento del
   decisor candidato como dominio de parada de un programa del modelo.
   No se presupone una enumeración de todas las funciones de Lean. -/
def diagonal (corre : Nat → Nat → Nat → Bool) (x : Nat) :=
  certificado (corre x) x

def compilaNegacion (corre : Nat → Nat → Nat → Bool) (d : Nat → Bool) :=
  ∃ e, ∀ x, certificado (corre e) x ↔ d x = false

theorem no_decisor (corre : Nat → Nat → Nat → Bool) (d : Nat → Bool)
    (programable : compilaNegacion corre d) : ¬ decideBien (diagonal corre) d := by
  obtain ⟨e,h⟩ := programable
  intro k
  have a : d e = true ↔ d e = false := (k e).trans (h e)
  cases u : d e with
  | true => exact Bool.noConfusion (u.symm.trans (a.mp u))
  | false => exact Bool.noConfusion ((a.mpr u).symm.trans u)

-- Ejemplo elemental de límite de una búsqueda truncada.
theorem tarde (n : Nat) :
    certificado (fun a b : Nat => decide (a = b)) (n+1) ∧
    ∀ b : Nat, b ≤ n → decide (n+1 = b) = false := by
  refine ⟨⟨n+1,decide_eq_true rfl⟩,?_⟩
  intro b h
  exact decide_eq_false (by omega)

end Sistemas

namespace Sistemas
variable {A : Type}

-- Reconocimiento por etapas. Una instancia negativa puede no terminar.
def etapa (v : A → Nat → Bool) (a : A) : Nat → Bool
  | 0 => v a 0
  | n+1 => etapa v a n || v a (n+1)

theorem prefijo (v : A → Nat → Bool) (a : A) (n : Nat) :
    etapa v a n = true ↔ ∃ k, k ≤ n ∧ v a k = true := by
  induction n with
  | zero =>
    refine ⟨fun h => ⟨0,Nat.le_refl _,h⟩,?_⟩
    rintro ⟨k,h,e⟩
    have : k = 0 := by omega
    subst k; exact e
  | succ n ih =>
    rw [etapa,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨k,h,e⟩ | h)
      · exact ⟨k,Nat.le.step h,e⟩
      · exact ⟨n+1,Nat.le_refl _,h⟩
    · rintro ⟨k,h,e⟩
      by_cases d : k = n+1
      · subst k; exact .inr e
      exact .inl ⟨k,by omega,e⟩

theorem semidecision (v : A → Nat → Bool) (a : A) :
    certificado v a ↔ ∃ n, etapa v a n = true := by
  constructor
  · rintro ⟨k,h⟩; exact ⟨k,(prefijo v a k).mpr ⟨k,Nat.le_refl _,h⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨k,_,e⟩ := (prefijo v a n).mp h
    exact ⟨k,e⟩

theorem ejemplo_topo : topo conflicto.dep (fun b => if b then 1 else 0) := by
  constructor
  · intro a b; cases a <;> cases b <;> decide
  · intro a b h
    change a = false ∧ b = true at h
    rw [h.1,h.2]; decide

end Sistemas

namespace Pendientes
open Reconstruccion Sistemas Sistemas.Prueba
variable {A V : Type}

/- 1. Alcance de la abstracción. Prueba no define cláusulas ni extensiones.
   En este sistema auxiliar la meta n tiene tamaño unario n+1. El único
   paso binario exige dos pruebas independientes del predecesor. La cota
   inferior vale para TODAS las pruebas, incluso con reiteraciones. -/
def inicio (n : Nat) := n = 0
def doble (a b c : Nat) := a = b ∧ c = a+1

def arbol : Nat → Prueba Nat
  | 0 => .base 0
  | n+1 => .unir (n+1) (arbol n) (arbol n)

theorem derivable (n : Nat) :
    valida inicio doble (arbol n) ∧ (arbol n).fin = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨⟨ih.1,ih.1,rfl,congrArg Nat.succ ih.2.symm⟩,rfl⟩

theorem inferior (p : Prueba Nat) (h : valida inicio doble p) :
    p.fin * p.fin + 1 ≤ p.tam := by
  induction p with
  | base n =>
    change n = 0 at h
    subst n
    exact Nat.le_refl _
  | reiterar p ih => exact Nat.le.step (ih h)
  | unir n p q i j =>
    have a := i h.1
    have b := j h.2.1
    obtain ⟨e,f⟩ := h.2.2
    change p.fin = q.fin at e
    change n = p.fin + 1 at f
    rw [← e] at b
    rw [fin,tam,f,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    have k : 2 * p.fin ≤ p.fin * p.fin + 1 := by
      by_cases d : 2 ≤ p.fin
      · exact Nat.le.step (Nat.mul_le_mul_right _ d)
      · have : p.fin = 0 ∨ p.fin = 1 := by omega
        rcases this with u | u <;> rw [u] <;> decide
    omega

theorem sin_lineal : ¬ ∃ C : Nat, ∀ n : Nat, ∃ p : Prueba Nat,
    valida inicio doble p ∧ p.fin = n ∧ p.tam ≤ C * (n+1) := by
  rintro ⟨C,h⟩
  obtain ⟨p,v,e,b⟩ := h (C+1)
  have k := inferior p v
  rw [e,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at k
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at b
  omega

/- 2. Cierre bajo cualquier secuencia finita de pasos de compresión
   válidos en cualquier subárbol. Se permite borrar reiteraciones y
   reemplazar una inferencia por una premisa de igual conclusión. -/
inductive Paso : Prueba A → Prueba A → Prop where
  | borrar (p) : Paso (.reiterar p) p
  | cortar (p q : Prueba A) : Paso (.unir p.fin p q) p
  | iz {p r} (a : A) (q) : Paso p r → Paso (.unir a p q) (.unir a r q)
  | de {q r} (a : A) (p) : Paso q r → Paso (.unir a p q) (.unir a p r)
  | bajo {p r} : Paso p r → Paso (.reiterar p) (.reiterar r)

def conserva (H : A → Prop) (R : A → A → A → Prop) (p q : Prueba A) :=
  q.fin = p.fin ∧ (valida H R p → valida H R q) ∧ q.tam < p.tam

theorem paso_valido (H : A → Prop) (R : A → A → A → Prop)
    {p q : Prueba A} (s : Paso p q) : conserva H R p q := by
  induction s with
  | borrar p => exact ⟨rfl,id,Nat.lt_succ_self _⟩
  | cortar p q => exact ⟨rfl,fun h => h.1,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
  | iz a q _ ih =>
    obtain ⟨e,f,k⟩ := ih
    refine ⟨rfl,fun h => ⟨f h.1,h.2.1,?_⟩,Nat.succ_lt_succ (Nat.add_lt_add_right k _)⟩
    rw [e]; exact h.2.2
  | de a p _ ih =>
    obtain ⟨e,f,k⟩ := ih
    refine ⟨rfl,fun h => ⟨h.1,f h.2.1,?_⟩,Nat.succ_lt_succ (Nat.add_lt_add_left k _)⟩
    rw [e]; exact h.2.2
  | bajo _ ih => exact ⟨ih.1,ih.2.1,Nat.succ_lt_succ ih.2.2⟩

theorem compresion (H : A → Prop) (R : A → A → A → Prop)
    {p q : Prueba A} (s : Camino Paso p q) : conserva H R p q := by
  induction s with
  | paso a => exact paso_valido H R a
  | mas _ a ih =>
    have k := paso_valido H R a
    exact ⟨k.1.trans ih.1,fun h => k.2.1 (ih.2.1 h),Nat.lt_trans k.2.2 ih.2.2⟩

/- 3. Se interpreta cada producción como inferencia de una premisa.
   La derivabilidad admite cero o más aplicaciones. El ejemplo usa
   consecuencia proposicional entre las dos constantes de verdad. -/
def genera (g : Gramatica A) (a b : A) :=
  ∃ i, produccion g i (a,b)

def completa (g : Gramatica A) (L : A → A → Prop) :=
  ∀ a b, L a b → antes (genera g) a b

def implica (a b : Bool) := a = true → b = true

theorem copia_exacta (a b : Bool) : antes (genera copia) a b ↔ a = b := by
  refine ⟨?_,fun e => .inl e⟩
  rintro (e | h)
  · exact e
  induction h with
  | paso e =>
    obtain ⟨_,p⟩ := e
    exact p.2.2
  | mas _ e ih =>
    obtain ⟨_,p⟩ := e
    exact ih.trans p.2.2

theorem solida_incompleta :
    (∀ a b, antes (genera copia) a b → implica a b) ∧ ¬ completa copia implica := by
  constructor
  · intro a b h e
    exact ((copia_exacta a b).mp h).symm.trans e
  · intro c
    exact Bool.noConfusion ((copia_exacta false true).mp (c false true (fun _ => rfl)))

/- 4. En conflicto incluso la ley global aislada tiene testigos. -/
theorem incompatibilidad :
    existe (locales conflicto) ∧ existe conflicto.ley ∧ ¬ existe (modelos conflicto) :=
  ⟨local_insuficiente.1,⟨fun b => (b,b),by intro h; contradiction⟩,local_insuficiente.2⟩

theorem criterio_plan (t : Plan A) {a : A} (ha : hojas t a)
    (solo : ∀ b, hojas t b → b = a) :
    existe (evaluar t) ↔ enlaces t a := by
  have k := refinar_unico (Q := enlaces t) ha solo
  constructor
  · rintro ⟨b,h⟩
    exact k.mp ⟨b,(composicion t b).mp h⟩
  · intro e
    obtain ⟨b,h⟩ := k.mpr e
    exact ⟨b,(composicion t b).mpr h⟩

/- 5. Para cualquier catálogo numerado de programas totales booleanos
   hay una familia con solución única puntual sin selector del catálogo.
   La especificación depende del catálogo. No se postula un evaluador
   computable universal de funciones totales. -/
def requisito (run : Nat → Nat → Bool) (n : Nat) (b : Bool) := b = !(run n n)

theorem sin_selector (run : Nat → Nat → Bool) :
    (∀ n, unico (requisito run n)) ∧
    ¬ ∃ e, ∀ n, requisito run n (run e n) := by
  refine ⟨fun n => ⟨_,rfl,fun _ h => h⟩,?_⟩
  rintro ⟨e,h⟩
  have d : run e e = !(run e e) := h e
  cases k : run e e <;> rw [k] at d <;> contradiction

/- 6. Máquina de pila para limpiar. Cada visita y cada reconstrucción
   de un nodo binario cuesta un paso. Etiquetas por referencia, operaciones
   de pila unitarias. Se demuestra ejecución, resultado y coste exacto. -/
inductive Op (A : Type) where
  | visitar (p : Prueba A)
  | montar (a : A)

def maquina : Nat → List (Op A) → List (Prueba A) → Option (List (Prueba A))
  | 0, [], s => some s
  | n+1, .visitar (.base a)::l, s => maquina n l (.base a::s)
  | n+1, .visitar (.reiterar p)::l, s => maquina n (.visitar p::l) s
  | n+1, .visitar (.unir a p q)::l, s =>
      maquina n (.visitar p::.visitar q::.montar a::l) s
  | n+1, .montar a::l, q::p::s => maquina n l (.unir a p q::s)
  | _, _, _ => none

def pasos : Prueba A → Nat
  | .base _ => 1
  | .reiterar p => pasos p + 1
  | .unir _ p q => (1 + pasos q) + pasos p + 1

theorem ejecucion (p : Prueba A) (l : List (Op A)) (s : List (Prueba A)) (n : Nat) :
    maquina (n + pasos p) (.visitar p::l) s = maquina n l (p.limpiar::s) := by
  induction p generalizing n l s with
  | base => rfl
  | reiterar p ih =>
    rw [pasos,← Nat.add_assoc,maquina,limpiar,ih]
  | unir a p q i j =>
    rw [pasos,← Nat.add_assoc,maquina,← Nat.add_assoc,← Nat.add_assoc,i,j,maquina,limpiar]

theorem tiempo_lineal (p : Prueba A) :
    maquina (pasos p) [.visitar p] [] = some [p.limpiar] ∧
    p.tam ≤ pasos p ∧ pasos p ≤ 2 * p.tam := by
  constructor
  · have h := ejecucion p [] [] 0
    rw [Nat.zero_add] at h
    exact h
  · induction p with
    | base => exact ⟨Nat.le_refl _,by change 1 ≤ 2; decide⟩
    | reiterar p ih => rw [pasos,tam]; omega
    | unir a p q i j => rw [pasos,tam]; omega

/- 7. Reducciones semánticas entre problemas de existencia del archivo.
   Los predicados son parámetros de orden superior. No se infiere un
   coste de traducción de fórmulas en una codificación finita. -/
def reduce {X Y : Type} (P : X → Prop) (Q : Y → Prop) (f : X → Y) :=
  ∀ x, P x ↔ Q (f x)

-- Se agrupan los nodos y se añade la ley global como restricción
-- de una producción sobre la asignación completa, con igualdad de copias.
def empaquetar (s : Instancia V A) : Instancia Unit (V → A × A) where
  g := ⟨1,fun _ => Eq,fun _ => locales s,fun _ => s.ley⟩
  tipo := fun _ => ⟨0,Nat.zero_lt_succ 0⟩
  dep := fun _ _ => False
  enlace := fun _ _ _ _ => True
  ley := total

theorem global_a_local :
    reduce (fun s : Instancia V A => existe (modelos s))
      (fun t => existe (locales t)) empaquetar := by
  intro s
  constructor
  · rintro ⟨f,h,k⟩
    exact ⟨fun _ => (f,f),fun _ => ⟨h,k,rfl⟩,fun _ _ _ => trivial⟩
  · rintro ⟨g,h,_⟩
    have a : locales s (g ()).1 ∧ s.ley (g ()).2 ∧ (g ()).1 = (g ()).2 := h ()
    exact ⟨(g ()).1,a.1,a.2.2.symm ▸ a.2.1⟩

theorem olvidar_falla :
    ¬ reduce (fun s : Instancia Bool Bool => existe (modelos s))
      (fun s => existe (locales s)) id :=
  fun h => local_insuficiente.2 ((h conflicto).mpr local_insuficiente.1)

end Pendientes

namespace Tres
/- CNF rectangular con huecos. Los índices de cláusula y variable son
   finitos en las instancias de decisión. true es polaridad positiva.
   El tamaño de los índices se cuenta en palabras de RAM. -/
abbrev CNF (I V : Type) := I → Fin 3 → Option (V × Bool)
variable {I V : Type} {m n : Nat}
def satisface (F : CNF I V) (x : V → Bool) :=
  ∀ i, ∃ j v, F i j = some (v,x v)
def sat (F : CNF I V) := ∃ x, satisface F x
def ocurre (F : CNF I V) (v : V) (p : I × Fin 3) :=
  ∃ b, F p.1 p.2 = some (v,b)

-- Una inyección de las posiciones de cada variable en tres colores.
def frecuencia (F : CNF I V) :=
  ∀ v, ∃ c : I × Fin 3 → Fin 3, ∀ p q, ocurre F v p → ocurre F v q →
    c p = c q → p = q

/- 5. Transformación de 3-SAT. Se reservan 3m+1 copias por variable,
   incluidas las no usadas. Así cada dirección se calcula sin buscar
   la próxima aparición. Los índices de entrada se declaran explícitamente. -/
abbrev Pos (m : Nat) := Fin (3*m+1)
abbrev Copia (m n : Nat) := Fin n × Pos m
abbrev Fila (m n : Nat) := Sum (Fin m) (Copia m n)

def indice (i : Fin m) (j : Fin 3) : Pos m := ⟨3*i.val+j.val,by omega⟩
def sig (k : Pos m) : Pos m :=
  if h : k.val < 3*m then ⟨k.val+1,by omega⟩ else ⟨0,by omega⟩

theorem sig_iny (a b : Pos m) (h : sig a = sig b) : a = b := by
  apply Fin.ext
  unfold sig at h
  split at h <;> split at h <;> have e := congrArg Fin.val h <;> simp only at e <;> omega

def traducir (F : CNF (Fin m) (Fin n)) : CNF (Fila m n) (Copia m n)
  | .inl i, j => (F i j).map (fun p => ((p.1,indice i j),p.2))
  | .inr (v,k), j => if j = 0 then some ((v,k),false) else
      if j = 1 then some ((v,sig k),true) else none

def color : Fila m n × Fin 3 → Fin 3
  | (.inl _,_) => 0
  | (.inr _,j) => if j = 0 then 1 else 2

theorem posicion (F : CNF (Fin m) (Fin n)) (v : Copia m n)
    (i : Fin m) (j : Fin 3) (h : ocurre (traducir F) v (.inl i,j)) :
    indice i j = v.2 := by
  obtain ⟨b,h⟩ := h
  change (F i j).map _ = some (v,b) at h
  cases e : F i j <;> rw [e] at h
  · contradiction
  · exact congrArg (fun t => t.1.2) (Option.some.inj h)

theorem enlace (F : CNF (Fin m) (Fin n)) (v a : Copia m n)
    (j : Fin 3) (h : ocurre (traducir F) v (.inr a,j)) :
    (j = 0 ∧ a = v) ∨ (j = 1 ∧ (a.1,sig a.2) = v) := by
  obtain ⟨b,h⟩ := h
  change traducir F (.inr a) j = some (v,b) at h
  rw [traducir] at h
  split at h
  · exact .inl ⟨by assumption,congrArg Prod.fst (Option.some.inj h)⟩
  split at h
  · exact .inr ⟨by assumption,congrArg Prod.fst (Option.some.inj h)⟩
  contradiction

theorem acotada (F : CNF (Fin m) (Fin n)) : frecuencia (traducir F) := by
  intro v
  refine ⟨color,?_⟩
  rintro ⟨i,j⟩ ⟨a,b⟩ h k e
  cases i with
  | inl i =>
    cases a with
    | inl a =>
      have u := congrArg Fin.val ((posicion F v i j h).trans (posicion F v a b k).symm)
      change 3*i.val+j.val = 3*a.val+b.val at u
      have d : i = a := Fin.ext (by omega)
      have f : j = b := Fin.ext (by omega)
      rw [d,f]
    | inr a => simp only [color] at e; split at e <;> contradiction
  | inr i =>
    cases a with
    | inl a => simp only [color] at e; split at e <;> contradiction
    | inr a =>
      rcases enlace F v i j h with ⟨rfl,u⟩ | ⟨rfl,u⟩ <;>
        rcases enlace F v a b k with ⟨rfl,w⟩ | ⟨rfl,w⟩
      · rw [u,w]
      · simp [color] at e
      · simp [color] at e
      · have z := u.trans w.symm
        have t := congrArg Prod.fst z; have r := congrArg Prod.snd z; have eq : i = a := Prod.ext t (sig_iny _ _ r)
        rw [eq]

theorem ciclo (f : Pos m → Bool) (h : ∀ k, f k = true → f (sig k) = true)
    (k : Pos m) : f k = f ⟨0,by omega⟩ := by
  have sube : ∀ a b : Pos m, a.val ≤ b.val → f a = true → f b = true := by
    intro a b d
    induction b using Fin.induction with
    | zero =>
      have e : a = 0 := Fin.ext (by exact Nat.eq_zero_of_le_zero d)
      rw [e]; exact id
    | succ i ih =>
      by_cases e : a = i.succ
      · rw [e]; exact id
      have s : sig i.castSucc = i.succ := by
        rw [sig]; split; · rfl
        · exact False.elim (by rename_i bad; exact bad i.isLt)
      intro t
      rw [← s]
      exact h _ (ih (by change a.val ≤ i.val; have u : a.val ≠ i.val+1 := fun r => e (Fin.ext r); change a.val ≤ i.val+1 at d; omega) t)
  let last : Pos m := ⟨3*m,by omega⟩
  have z : sig last = ⟨0,by omega⟩ := by rw [sig,dif_neg (Nat.lt_irrefl _)]
  have a := sube ⟨0,by omega⟩ k (Nat.zero_le _)
  have b := fun t => h last (sube k last (by dsimp [last]; omega) t)
  rw [z] at b
  cases u : f k <;> cases w : f ⟨0,by omega⟩ <;> try rfl
  · exact Bool.noConfusion (u.symm.trans (a w))
  · exact Bool.noConfusion (w.symm.trans (b u))

theorem equivalencia (F : CNF (Fin m) (Fin n)) : sat F ↔ sat (traducir F) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun p => x p.1,?_⟩
    rintro (i | ⟨v,k⟩)
    · obtain ⟨j,v,e⟩ := h i
      exact ⟨j,(v,indice i j),by rw [traducir,e]; rfl⟩
    · cases e : x v with
      | false => exact ⟨0,(v,k),by change _ = some (_,x v); rw [e]; rfl⟩
      | true => exact ⟨1,(v,sig k),by change _ = some (_,x v); rw [e]; rfl⟩
  · rintro ⟨x,h⟩
    have mismo (v : Fin n) (k : Pos m) : x (v,k) = x (v,⟨0,by omega⟩) := by
      apply ciclo (fun a => x (v,a)) _ k
      intro a ha
      obtain ⟨j,p,e⟩ := h (.inr (v,a))
      rw [traducir] at e
      split at e
      · have u := Option.some.inj e
        have t := congrArg Prod.fst u
        change (v,a) = p at t
        subst p
        exact Bool.noConfusion ((congrArg Prod.snd u).trans ha)
      split at e
      · have u := Option.some.inj e
        have t := congrArg Prod.fst u
        change (v,sig a) = p at t
        subst p
        exact (congrArg Prod.snd u).symm
      contradiction
    refine ⟨fun v => x (v,⟨0,by omega⟩),?_⟩
    intro i
    obtain ⟨j,⟨v,k⟩,e⟩ := h (.inl i)
    refine ⟨j,v,?_⟩
    rw [traducir] at e
    cases u : F i j with
    | none => rw [u] at e; contradiction
    | some p =>
      rw [u] at e
      have t := congrArg (fun z => (z.1.1,z.2)) (Option.some.inj e)
      change p = (v,x (v,k)) at t
      rw [mismo] at t
      exact congrArg some t

-- m filas originales y n(3m+1) binarias. Tres celdas por fila.
theorem salida (m n : Nat) :
    3*(m+n*(3*m+1)) ≤ 12*(m+n+1)*(m+n+1) := by
  have h := Nat.mul_le_mul (show n ≤ m+n+1 by omega)
    (show 3*m+1 ≤ 3*(m+n+1) by omega)
  have k := Nat.mul_le_mul_right (m+n+1) (show 1 ≤ m+n+1 by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm (m+n+1) 3,Nat.mul_assoc] at h
  rw [Nat.mul_assoc]
  omega

/- 1–4. Resolución extendida arbórea. Las extensiones se declaran una
   sola vez en orden. Cada puerta z equivale a la conjunción de dos
   literales anteriores. Las cláusulas de definición son axiomas
   reutilizables. El árbol no comparte derivaciones. -/
variable {g : Nat}
abbrev Lit (d : Nat) := Fin d × Bool
abbrev Cl (d : Nat) := Lit d → Bool
abbrev Puertas (n g : Nat) := Fin g → Lit (n+g) × Lit (n+g)
def neg (l : Lit n) : Lit n := (l.1,!l.2)
def nuevo (n : Nat) (i : Fin g) : Lit (n+g) := (⟨n+i.val,by omega⟩,true)

def ordenada (D : Puertas n g) (i : Fin g) : Bool :=
  decide ((D i).1.1.val < n+i.val) && decide ((D i).2.1.val < n+i.val)

def original (F : CNF (Fin m) (Fin n)) (g : Nat) (i : Fin m) (l : Lit (n+g)) : Bool :=
  let hit := fun j => match F i j with
    | none => false
    | some (v,b) => decide (l.1.val = v.val ∧ l.2 = b)
  hit 0 || hit 1 || hit 2

def definicion (D : Puertas n g) (i : Fin g) (j : Fin 3) (l : Lit (n+g)) : Bool :=
  let z := nuevo n i
  let (a,b) := D i
  if j = 0 then decide (l = neg z ∨ l = a)
  else if j = 1 then decide (l = neg z ∨ l = b)
  else decide (l = z ∨ l = neg a ∨ l = neg b)

def resolvente (u : Lit n) (a b : Cl n) (l : Lit n) :=
  (a l && decide (l ≠ u)) || (b l && decide (l ≠ neg u))

-- Formato anotado. Cada nodo lleva su fila de bits, incluso las hojas.
inductive Arbol (m n g : Nat) where
  | entrada (i : Fin m) (c : Cl (n+g))
  | puerta (i : Fin g) (j : Fin 3) (c : Cl (n+g))
  | res (u : Lit (n+g)) (c : Cl (n+g)) (a b : Arbol m n g)

def fila : Arbol m n g → Cl (n+g)
  | .entrada _ c | .puerta _ _ c | .res _ c _ _ => c

def nodos : Arbol m n g → Nat
  | .entrada .. | .puerta .. => 1
  | .res _ _ a b => nodos a + nodos b + 1

def igual (a b : Cl n) := ∀ l, a l = b l
def vacia : Cl n := fun _ => false
variable (F : CNF (Fin m) (Fin n)) (D : Puertas n g)

-- Especificación relacional independiente del algoritmo.
inductive Deriva : Arbol m n g → Prop where
  | dato {i c} : igual c (original F g i) → Deriva (.entrada i c)
  | ext {i j c} : igual c (definicion D i j) → Deriva (.puerta i j c)
  | paso {a b u c} : Deriva a → Deriva b →
      fila a u = true → fila b (neg u) = true →
      igual c (resolvente u (fila a) (fila b)) → Deriva (.res u c a b)

def refuta (t : Arbol m n g) :=
  (∀ i, ordenada D i = true) ∧ Deriva F D t ∧ igual (fila t) vacia

-- Enunciado pendiente, sin postular su verdad. Tamaño en líneas,
-- contando una unidad por declaración y por nodo, no los bits de anotación.
def lineal : Prop := ∃ C : Nat, ∀ {m n : Nat} (P : CNF (Fin m) (Fin n)),
  frecuencia P → ¬ sat P → ∃ (g : Nat) (E : Puertas n g) (t : Arbol m n g),
    refuta P E t ∧ g + nodos t ≤ C * (m+n+1)

/- Máquina de barrido sin cortocircuito. Cada instrucción local tiene
   aridad acotada. Las tablas de entrada son matrices explícitas en RAM.
   Un paso compara dos polaridades de una columna o valida una puerta.
   Un paso de control por nodo combina los resultados y verifica pivotes.
   La pila de llamadas implementa el recorrido postorden. -/
structure Registro where
  ok : Bool
  tiempo : Nat

def barrer : (d : Nat) → (Fin d → Bool) → Registro
  | 0, _ => ⟨true,0⟩
  | d+1, p =>
    let r := barrer d (fun i => p i.castSucc)
    ⟨r.ok && p ⟨d,Nat.lt_succ_self _⟩,r.tiempo+1⟩

theorem barrido (d : Nat) (p : Fin d → Bool) :
    ((barrer d p).ok = true ↔ ∀ i, p i = true) ∧ (barrer d p).tiempo = d := by
  induction d with
  | zero => exact ⟨⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩,rfl⟩
  | succ d ih =>
    have k := ih (fun i => p i.castSucc)
    rw [barrer]
    simp only [Bool.and_eq_true,k.1,k.2]
    refine ⟨?_,trivial⟩
    constructor
    · rintro ⟨a,b⟩ i
      by_cases h : i.val < d
      · exact a ⟨i.val,h⟩
      have e : i = ⟨d,Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
      exact e.symm ▸ b
    · exact fun h => ⟨fun i => h i.castSucc,h _⟩

def comparar (a b : Cl n) := barrer n (fun i =>
  decide (a (i,true) = b (i,true)) && decide (a (i,false) = b (i,false)))

theorem compara (a b : Cl n) :
    (comparar a b).ok = true ↔ igual a b := by
  unfold comparar
  rw [(barrido _ _).1]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro h ⟨i,s⟩
    cases s
    · exact (h i).2
    · exact (h i).1
  · exact fun h i => ⟨h _,h _⟩

theorem ticks (a b : Cl n) : (comparar a b).tiempo = n := (barrido n _).2

def visitar : Arbol m n g → Registro
  | .entrada i c =>
    let r := comparar c (original F g i)
    ⟨r.ok,r.tiempo+1⟩
  | .puerta i j c =>
    let r := comparar c (definicion D i j)
    ⟨r.ok,r.tiempo+1⟩
  | .res u c a b =>
    let x := visitar a
    let y := visitar b
    let r := comparar c (resolvente u (fila a) (fila b))
    ⟨x.ok && (y.ok && (fila a u && (fila b (neg u) && r.ok))),
      x.tiempo+y.tiempo+(r.tiempo+1)⟩

def reconocer (t : Arbol m n g) : Registro :=
  let x := barrer g (ordenada D)
  let y := visitar F D t
  let z := comparar (fila t) vacia
  ⟨x.ok && (y.ok && z.ok),x.tiempo+y.tiempo+z.tiempo+1⟩

theorem gramatica (t : Arbol m n g) :
    (visitar F D t).ok = true ↔ Deriva F D t := by
  induction t with
  | entrada i c =>
    simp only [visitar,compara]
    constructor
    · exact Deriva.dato
    · intro h; cases h with | dato e => exact e
  | puerta i j c =>
    simp only [visitar,compara]
    constructor
    · exact Deriva.ext
    · intro h; cases h with | ext e => exact e
  | res u c a b i j =>
    simp only [visitar,Bool.and_eq_true,i,j,compara]
    constructor
    · rintro ⟨x,y,p,q,e⟩; exact .paso x y p q e
    · intro h; cases h with | paso x y p q e => exact ⟨x,y,p,q,e⟩

theorem exacto (t : Arbol m n g) :
    (reconocer F D t).ok = true ↔ refuta F D t := by
  simp only [reconocer,Bool.and_eq_true,(barrido _ _).1,gramatica,compara,refuta]

theorem coste_arbol (t : Arbol m n g) :
    (visitar F D t).tiempo = nodos t * (n+g+1) := by
  induction t with
  | entrada => simp only [visitar,ticks,nodos,Nat.one_mul]
  | puerta => simp only [visitar,ticks,nodos,Nat.one_mul]
  | res u c a b i j => simp only [visitar,ticks,nodos,i,j,Nat.add_mul,Nat.one_mul]

theorem coste_total (t : Arbol m n g) :
    (reconocer F D t).tiempo = g + nodos t * (n+g+1) + (n+g) + 1 := by
  simp only [reconocer,(barrido _ _).2,coste_arbol,ticks]

/- Presentación sin anotaciones del cálculo. El índice numérico cuenta
   los nodos. La regla de resolución usa pertenencia y diferencia de
   conjuntos de literales, independientemente de la función resolvente. -/
inductive Calculo : Cl (n+g) → Nat → Prop where
  | dato (i) : Calculo (original F g i) 1
  | ext (i j) : Calculo (definicion D i j) 1
  | resolver {a b c r s} (u : Lit (n+g)) :
      Calculo a r → Calculo b s → a u = true → b (neg u) = true →
      (∀ l, c l = true ↔ (a l = true ∧ l ≠ u) ∨ (b l = true ∧ l ≠ neg u)) →
      Calculo c (r+s+1)

theorem regla (a b c : Cl n) (u : Lit n) :
    igual c (resolvente u a b) ↔
      ∀ l, c l = true ↔ (a l = true ∧ l ≠ u) ∨ (b l = true ∧ l ≠ neg u) := by
  have e (l) : resolvente u a b l = true ↔
      (a l = true ∧ l ≠ u) ∨ (b l = true ∧ l ≠ neg u) := by
    simp only [resolvente,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h l; rw [h l]; exact e l
  · intro h l
    have k := (h l).trans (e l).symm
    cases a' : c l <;> cases b' : resolvente u a b l <;> simp_all only [Bool.false_eq_true,not_true_eq_false,iff_false,iff_true]

theorem anotar {c : Cl (n+g)} {r : Nat} (h : Calculo F D c r) :
    ∃ t, Deriva F D t ∧ fila t = c ∧ nodos t = r := by
  induction h with
  | dato i => exact ⟨_,.dato (i:=i) (fun _ => rfl),rfl,rfl⟩
  | ext i j => exact ⟨_,.ext (i:=i) (j:=j) (fun _ => rfl),rfl,rfl⟩
  | resolver u _ _ p q k i j =>
    obtain ⟨a,x,rfl,rfl⟩ := i
    obtain ⟨b,y,rfl,rfl⟩ := j
    exact ⟨_,.paso x y p q ((regla _ _ _ u).mpr k),rfl,rfl⟩

theorem extraer {t : Arbol m n g} (h : Deriva F D t) :
    Calculo F D (fila t) (nodos t) := by
  induction h with
  | @dato i c e =>
    change Calculo F D c 1
    rw [show c = original F g i from funext e]
    exact .dato i
  | @ext i j c e =>
    change Calculo F D c 1
    rw [show c = definicion D i j from funext e]
    exact .ext i j
  | paso _ _ p q e i j => exact .resolver _ i j p q ((regla _ _ _ _).mp e)

theorem correspondencia (r : Nat) :
    ((∀ i, ordenada D i = true) ∧ Calculo F D vacia r) ↔
    ∃ t, (reconocer F D t).ok = true ∧ nodos t = r := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨t,d,e,k⟩ := anotar F D h
    exact ⟨t,(exacto F D t).mpr ⟨o,d,fun l => congrFun e l⟩,k⟩
  · rintro ⟨t,h,rfl⟩
    obtain ⟨o,d,e⟩ := (exacto F D t).mp h
    exact ⟨o,by rw [← show fila t = vacia from funext e]; exact extraer F D d⟩

/- Solidez. Se construye la extensión de cualquier asignación original
   por inducción sobre el número de puertas ya evaluadas. -/
def valor (x : Fin n → Bool) (l : Lit n) := decide (x l.1 = l.2)
def cumple (x : Fin n → Bool) (c : Cl n) := ∃ l, c l = true ∧ valor x l = true

theorem opuesto (x : Fin n → Bool) (l : Lit n) : valor x (neg l) = !valor x l := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases e : x v <;> simp [neg,valor,e]

def coherente (x : Fin (n+g) → Bool) (i : Fin g) :=
  valor x (nuevo n i) = (valor x (D i).1 && valor x (D i).2)

theorem extender (o : ∀ i, ordenada D i = true) (a : Fin n → Bool)
    (k : Nat) (hk : k ≤ g) :
    ∃ x : Fin (n+g) → Bool, (∀ v : Fin n, x ⟨v.val,by omega⟩ = a v) ∧
      ∀ i : Fin g, i.val < k → coherente D x i := by
  induction k with
  | zero =>
    refine ⟨fun v => if h : v.val < n then a ⟨v.val,h⟩ else false,?_,?_⟩
    · intro v; simp [v.isLt]
    · intro i h; omega
  | succ k ih =>
    obtain ⟨x,h,e⟩ := ih (by omega)
    let j : Fin g := ⟨k,hk⟩
    let y := fun v : Fin (n+g) => if v.val = n+k then
      (valor x (D j).1 && valor x (D j).2) else x v
    have prev (l : Lit (n+g)) (u : l.1.val < n+k) : valor y l = valor x l := by
      simp [valor,y,Nat.ne_of_lt u]
    refine ⟨y,?_,?_⟩
    · intro v
      have d : v.val ≠ n+k := by omega
      simp only [y,if_neg d,h]
    intro i hi
    have b := o i
    simp only [ordenada,Bool.and_eq_true,decide_eq_true_eq] at b
    unfold coherente
    rw [prev _ (show (D i).1.1.val < n+k by omega),
        prev _ (show (D i).2.1.val < n+k by omega)]
    by_cases u : i.val < k
    · rw [prev (nuevo n i) (by change n+i.val < n+k; omega)]
      exact e i u
    have eq : i = j := Fin.ext (by change i.val = k; omega)
    subst i
    simp [valor,y,nuevo,j]

theorem puertas_validas (x : Fin (n+g) → Bool) (i : Fin g) (j : Fin 3)
    (h : coherente D x i) : cumple x (definicion D i j) := by
  unfold coherente at h
  by_cases p : j = 0
  · by_cases a : valor x (D i).1 = true
    · exact ⟨_,by simp [definicion,p],a⟩
    · exact ⟨neg (nuevo n i),by simp [definicion,p],by rw [opuesto,h]; simp [a]⟩
  by_cases q : j = 1
  · by_cases b : valor x (D i).2 = true
    · exact ⟨_,by simp [definicion,p,q],b⟩
    · exact ⟨neg (nuevo n i),by simp [definicion,p,q],by rw [opuesto,h]; simp [b]⟩
  cases a : valor x (D i).1 with
  | false => exact ⟨neg (D i).1,by simp [definicion,p,q],by rw [opuesto,a]; rfl⟩
  | true =>
    cases b : valor x (D i).2 with
    | false => exact ⟨neg (D i).2,by simp [definicion,p,q],by rw [opuesto,b]; rfl⟩
    | true => exact ⟨nuevo n i,by simp [definicion,p,q],by rw [h,a,b]; rfl⟩

theorem solidez (t : Arbol m n g) (ok : (reconocer F D t).ok = true) : ¬ sat F := by
  obtain ⟨o,d,z⟩ := (exacto F D t).mp ok
  rintro ⟨a,ha⟩
  obtain ⟨x,h,e⟩ := extender D o a g (Nat.le_refl g)
  have base (i : Fin m) : cumple x (original F g i) := by
    obtain ⟨j,v,u⟩ := ha i
    refine ⟨(⟨v.val,by omega⟩,a v),?_,decide_eq_true (h v)⟩
    have q : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases q with rfl | rfl | rfl <;> simp [original,u]
  have sound : ∀ {c r}, Calculo F D c r → cumple x c := by
    intro c r deriv
    induction deriv with
    | dato i => exact base i
    | ext i j => exact puertas_validas D x i j (e i i.isLt)
    | resolver u _ _ _ _ k left right =>
      obtain ⟨l,p,b⟩ := left
      obtain ⟨s,q,f⟩ := right
      by_cases a' : l = u
      · subst l
        have ne : s ≠ neg u := by
          intro eq
          rw [eq,opuesto,b] at f
          contradiction
        exact ⟨s,(k s).mpr (.inr ⟨q,ne⟩),f⟩
      exact ⟨l,(k l).mpr (.inl ⟨p,a'⟩),b⟩
  obtain ⟨l,b,_⟩ := sound (extraer F D d)
  exact Bool.noConfusion ((z l).symm.trans b)

/- Verificación de SAT con asignación explícita. Un paso por fila
   prueba sus tres celdas con acceso directo. -/
def filaSAT (a : Fin n → Bool) (i : Fin m) : Bool :=
  let hit := fun j => match F i j with
    | none => false
    | some (v,b) => decide (a v = b)
  hit 0 || hit 1 || hit 2

theorem verificarSAT (a : Fin n → Bool) :
    ((barrer m (filaSAT F a)).ok = true ↔ satisface F a) ∧
    (barrer m (filaSAT F a)).tiempo = m := by
  refine ⟨?_,(barrido _ _).2⟩
  rw [(barrido _ _).1]
  have test (i : Fin m) (j : Fin 3) :
      (match F i j with
       | none => false
       | some (v,b) => decide (a v = b)) = true ↔ ∃ v, F i j = some (v,a v) := by
    cases u : F i j with
    | none => simp
    | some p =>
      obtain ⟨v,b⟩ := p
      simp [eq_comm]
  simp only [filaSAT,Bool.or_eq_true,test]
  constructor
  · intro h i
    rcases h i with (p | q) | r
    · exact ⟨0,p⟩
    · exact ⟨1,q⟩
    · exact ⟨2,r⟩
  · intro h i
    obtain ⟨j,p⟩ := h i
    have q : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases q with rfl | rfl | rfl
    · exact .inl (.inl p)
    · exact .inl (.inr p)
    · exact .inr p

/- Materialización de la reducción. Un registro de salida incluye su
   dirección y los tres campos. Un paso de emisión escribe una fila con
   un número constante de operaciones de palabra. El contador recorre
   primero las m filas y después un bloque de 3m+1 por variable. -/
abbrev RegistroFila (m n : Nat) :=
  Fila m n × (Option (Copia m n × Bool) × Option (Copia m n × Bool) × Option (Copia m n × Bool))

def emitir (i : Fila m n) : RegistroFila m n :=
  (i,traducir F i 0,traducir F i 1,traducir F i 2)

-- Bucle con acumulador. Cada ejecución del cuerpo añade b registros.
def bucle {A : Type} {d : Nat} (body : Fin d → List A → List A) :
    (k : Nat) → k ≤ d → List A → List A
  | 0, _, s => s
  | k+1, h, s => bucle body k (by omega) (body ⟨k,h⟩ s)

theorem recorrido {A : Type} {d : Nat} (body : Fin d → List A → List A)
    (b : Nat) (h : ∀ i s, (body i s).length = b + s.length)
    (k : Nat) (u : k ≤ d) (s : List A) :
    (bucle body k u s).length = k*b + s.length := by
  induction k generalizing s with
  | zero => simp [bucle]
  | succ k ih => rw [bucle,ih,h,Nat.succ_mul,Nat.add_assoc]

theorem contenido {A : Type} {d : Nat} (body : Fin d → List A → List A)
    (P : Fin d → A → Prop) (h : ∀ i s a, a ∈ body i s ↔ P i a ∨ a ∈ s)
    (k : Nat) (u : k ≤ d) (s : List A) (a : A) :
    a ∈ bucle body k u s ↔ (∃ i : Fin d, i.val < k ∧ P i a) ∨ a ∈ s := by
  induction k generalizing s with
  | zero => simp [bucle]
  | succ k ih =>
    rw [bucle,ih,h]
    constructor
    · rintro (⟨i,p,q⟩ | r | r)
      · exact .inl ⟨i,by omega,q⟩
      · exact .inl ⟨⟨k,u⟩,Nat.lt_succ_self _,r⟩
      · exact .inr r
    · rintro (⟨i,p,q⟩ | r)
      · by_cases e : i.val < k
        · exact .inl ⟨i,e,q⟩
        have z : i = ⟨k,u⟩ := Fin.ext (by simp; omega)
        exact .inr (.inl (z ▸ q))
      exact .inr (.inr r)

def lote {A : Type} {d : Nat} (f : Fin d → A) :=
  bucle (fun i s => f i :: s) d (Nat.le_refl _)

theorem largo {A : Type} {d : Nat} (f : Fin d → A) (s : List A) :
    (lote f s).length = d+s.length := by
  unfold lote
  rw [recorrido _ 1 (by intro _ l; simp [Nat.add_comm]),Nat.mul_one]

theorem elementos {A : Type} {d : Nat} (f : Fin d → A) (s : List A) (a : A) :
    a ∈ lote f s ↔ (∃ i, a = f i) ∨ a ∈ s := by
  unfold lote
  rw [contenido _ (fun i z => z = f i) (fun _ _ _ => List.mem_cons)]
  simp only [Fin.isLt,true_and]

def bloque (v : Fin n) := lote (fun k : Pos m => emitir F (.inr (v,k)))
def construir := lote (fun i => emitir F (.inl i)) (bucle (bloque F) n (Nat.le_refl _) [])

theorem emisiones : (construir F).length = m+n*(3*m+1) := by
  unfold construir
  rw [largo,recorrido (bloque F) (3*m+1) (fun _ s => largo _ s)]
  rfl

theorem materializacion (a : RegistroFila m n) :
    a ∈ construir F ↔ ∃ i, a = emitir F i := by
  unfold construir
  rw [elementos,contenido (bloque F) (fun v z => ∃ k, z = emitir F (.inr (v,k)))
    (fun _ _ _ => elementos _ _ _)]
  constructor
  · rintro (⟨i,e⟩ | ⟨v,_,k,e⟩ | h)
    · exact ⟨.inl i,e⟩
    · exact ⟨.inr (v,k),e⟩
    · contradiction
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact .inl ⟨i,rfl⟩
    | inr p => exact .inr (.inl ⟨p.1,p.1.isLt,p.2,rfl⟩)

theorem reduccion :
    frecuencia (traducir F) ∧ (sat F ↔ sat (traducir F)) ∧
    3*(construir F).length ≤ 12*(m+n+1)*(m+n+1) :=
  ⟨acotada F,equivalencia F,by rw [emisiones]; exact salida m n⟩

end Tres

namespace Auditoria
open Tres Reconstruccion

/- Convenciones de esta revisión. El original solo nombraba Tres.lineal.
   CompleteObservation se parametriza por una observación finita concreta.
   Se pide conservar la existencia de al menos un testigo admisible.
   No se exige recuperar cada derivación ni decidir SAT por definición.
   El criterio de consecuencia usado es refina X Y, o sea que todo
   testigo de las restricciones X satisface Y. -/
abbrev LinearERBound := Tres.lineal
variable {m n : Nat}
abbrev Formula (m n : Nat) := CNF (Fin m) (Fin n)
structure Cert (m n : Nat) where
  g : Nat
  D : Puertas n g
  t : Arbol m n g

variable (F : Formula m n) (B : Nat) (L : List (Cert m n))

def valido (w : Cert m n) := refuta F w.D w.t
def corto (w : Cert m n) := w.g + nodos w.t ≤ B
def admisible := inter (valido F) (corto (m:=m) (n:=n) B)
def observado := inter (admisible F B) (fun w => w ∈ L)
def CompleteObservation := existe (admisible F B) → existe (observado F B L)

def verificar (w : Cert m n) :=
  (reconocer F w.D w.t).ok && decide (w.g + nodos w.t ≤ B)

theorem verificacion (w : Cert m n) :
    verificar F B w = true ↔ admisible F B w := by
  rw [verificar,Bool.and_eq_true,exacto,decide_eq_true_eq]
  exact Iff.rfl

-- Procedimiento ejecutable sobre una lista suministrada. Devuelve datos.
def seleccionar := L.find? (verificar F B)

theorem testigo {w : Cert m n} (h : seleccionar F B L = some w) :
    observado F B L w ∧ ¬ sat F := by
  have a := (verificacion F B w).mp (List.find?_some h)
  exact ⟨⟨a,List.mem_of_find?_eq_some h⟩,
    solidez F w.D w.t ((exacto F w.D w.t).mpr a.1)⟩

theorem alcance :
    (∃ w, seleccionar F B L = some w) ↔ existe (observado F B L) := by
  constructor
  · rintro ⟨w,h⟩; exact ⟨w,(testigo F B L h).1⟩
  · rintro ⟨w,a,p⟩
    cases h : seleccionar F B L with
    | some z => exact ⟨z,rfl⟩
    | none => exact False.elim ((List.find?_eq_none.mp h) w p ((verificacion F B w).mpr a))

-- Criterio exacto. El éxito implica insatisfacibilidad sin premisas.
-- Para la conversa hacen falta ambos pasos en la cadena de existencias.
theorem criterio :
    ((¬ sat F) ↔ ∃ w, seleccionar F B L = some w) ↔
    ((¬ sat F → existe (admisible F B)) ∧ CompleteObservation F B L) := by
  rw [alcance]
  constructor
  · intro h
    constructor
    · intro u
      obtain ⟨w,a,_⟩ := h.mp u
      exact ⟨w,a⟩
    · rintro ⟨w,a⟩
      exact h.mp (solidez F w.D w.t ((exacto F w.D w.t).mpr a.1))
  · rintro ⟨h,k⟩
    refine ⟨fun u => k (h u),?_⟩
    rintro ⟨w,a,_⟩
    exact solidez F w.D w.t ((exacto F w.D w.t).mpr a.1)

-- Tras eliminar las anotaciones, la obligación es una cota uniforme
-- sobre derivaciones de la cláusula vacía. correspondencia preserva r.
theorem obligacion :
    LinearERBound ↔ ∃ C : Nat, ∀ {i j : Nat} (P : Formula i j),
      frecuencia P → ¬ sat P → ∃ (g : Nat) (D : Puertas j g) (r : Nat),
      ((∀ k, ordenada D k = true) ∧ Calculo P D vacia r) ∧
      g + r ≤ C * (i+j+1) := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro i j P f u
    obtain ⟨g,D,t,a,b⟩ := h P f u
    exact ⟨g,D,nodos t,(correspondencia P D _).mpr
      ⟨t,(exacto P D t).mpr a,rfl⟩,b⟩
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro i j P f u
    obtain ⟨g,D,r,a,b⟩ := h P f u
    obtain ⟨t,v,rfl⟩ := (correspondencia P D r).mp a
    exact ⟨g,D,t,(exacto P D t).mp v,b⟩

-- Contraejemplos dentro del cálculo. Una sola cláusula vacía.
def contradiccion : Formula 1 0 := fun _ _ => none
def minimo : Cert 1 0 := ⟨0,fun i => Fin.elim0 i,.entrada 0 vacia⟩

theorem omision :
    frecuencia contradiccion ∧ existe (admisible contradiccion 1) ∧
    ¬ CompleteObservation contradiccion 1 [] := by
  have a : existe (admisible contradiccion 1) :=
    ⟨minimo,(verificacion _ _ _).mp rfl⟩
  refine ⟨fun v => Fin.elim0 v,a,?_⟩
  intro h
  obtain ⟨w,_,p⟩ := h a
  contradiction

-- La cobertura con presupuesto cero es vacua incluso ante una contradicción.
theorem cobertura_vacua :
    CompleteObservation contradiccion 0 [] ∧ ¬ sat contradiccion ∧
    ¬ existe (admisible contradiccion 0) := by
  have no : ¬ existe (admisible contradiccion 0) := by
    rintro ⟨⟨g,D,t⟩,_,b⟩
    change g + nodos t ≤ 0 at b
    cases t <;> rw [nodos] at b <;> omega
  refine ⟨fun a => (no a).elim,?_,no⟩
  rintro ⟨x,h⟩
  obtain ⟨j,v,_⟩ := h 0
  exact Fin.elim0 v

end Auditoria

namespace Auditoria
open Tres

/- El observador se suministra como parámetro. Una función arbitraria de
   Lean puede ser no computable. Para ejecutar la búsqueda uniforme se
   necesita código efectivo para O y una constante concreta C. El coste
   de generar la lista y recorrerla no lo acota coste_total. -/
abbrev Observador := ∀ {m n : Nat}, Formula m n → Nat → List (Cert m n)

theorem uniforme (O : Observador) :
    (∃ C : Nat, ∀ {m n : Nat} (F : Formula m n), frecuencia F →
      let B := C*(m+n+1)
      ((¬ sat F) ↔ ∃ w, seleccionar F B (O F B) = some w)) ↔
    ∃ C : Nat,
      (∀ {m n : Nat} (F : Formula m n), frecuencia F → ¬ sat F →
        Reconstruccion.existe (admisible F (C*(m+n+1)))) ∧
      (∀ {m n : Nat} (F : Formula m n), frecuencia F →
        CompleteObservation F (C*(m+n+1)) (O F (C*(m+n+1)))) := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun {_ _} F f => ((criterio F _ (O F _)).mp (h F f)).1,
      fun {_ _} F f => ((criterio F _ (O F _)).mp (h F f)).2⟩
  · rintro ⟨C,h,k⟩
    exact ⟨C,fun {_ _} F f => (criterio F _ (O F _)).mpr ⟨h F f,k F f⟩⟩

-- La primera mitad de la condición uniforme, cuantificada sobre C,
-- es exactamente la propiedad original, con los tres datos empaquetados.
theorem cota_uniforme :
    LinearERBound ↔ ∃ C : Nat, ∀ {m n : Nat} (F : Formula m n),
      frecuencia F → ¬ sat F → Reconstruccion.existe (admisible F (C*(m+n+1))) := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro m n F f u
    obtain ⟨g,D,t,v,b⟩ := h F f u
    exact ⟨⟨g,D,t⟩,v,b⟩
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro m n F f u
    obtain ⟨w,v,b⟩ := h F f u
    exact ⟨w.g,w.D,w.t,v,b⟩

end Auditoria

/- Auditoría reproducible. #print axioms informa de dependencias
   fundacionales transitivas. Las hipótesis locales constan en las firmas.
   Inspeccionar una definición de Prop no equivale a probarla. -/
#print axioms Auditoria.LinearERBound
#print axioms Auditoria.CompleteObservation
#print axioms Reconstruccion.reflexiva
#print axioms Reconstruccion.transitiva
#print axioms Reconstruccion.equivalencia
#print axioms Reconstruccion.infimo
#print axioms Reconstruccion.conmutativa
#print axioms Reconstruccion.idempotente
#print axioms Reconstruccion.monotonia
#print axioms Reconstruccion.proyecciones_mono
#print axioms Reconstruccion.proyectar_refina
#print axioms Reconstruccion.conserva_izq
#print axioms Reconstruccion.con_relacion
#print axioms Reconstruccion.inclusion
#print axioms Reconstruccion.exactitud
#print axioms Reconstruccion.existencia
#print axioms Reconstruccion.recuperacion
#print axioms Reconstruccion.unicidad
#print axioms Reconstruccion.composicion
#print axioms Reconstruccion.Ejemplos.misma_imagen
#print axioms Reconstruccion.Ejemplos.par_espurio
#print axioms Reconstruccion.Ejemplos.local_sin_global
#print axioms Reconstruccion.Ejemplos.incompatibles
#print axioms Reconstruccion.Ejemplos.cadena_unica
#print axioms Redes.dos
#print axioms Redes.sin_lazos
#print axioms Redes.extender
#print axioms Redes.crece
#print axioms Redes.recorte
#print axioms Redes.reducir
#print axioms Redes.potencia
#print axioms Redes.cubrir_rama
#print axioms Redes.cota
#print axioms Redes.longitud
#print axioms Redes.vertices
#print axioms Redes.tabla
#print axioms Redes.clasificacion
#print axioms Redes.signo_importa
#print axioms Sistemas.maximal
#print axioms Sistemas.global_local
#print axioms Sistemas.local_insuficiente
#print axioms Sistemas.concatenar
#print axioms Sistemas.orden
#print axioms Sistemas.ascenso
#print axioms Sistemas.sin_ciclos
#print axioms Sistemas.cuenta_mono
#print axioms Sistemas.cuenta_lt
#print axioms Sistemas.topologica
#print axioms Sistemas.bucle
#print axioms Sistemas.Prueba.conclusion
#print axioms Sistemas.Prueba.preserva
#print axioms Sistemas.Prueba.semantica
#print axioms Sistemas.Prueba.balance
#print axioms Sistemas.Prueba.reduccion
#print axioms Sistemas.Prueba.crecer
#print axioms Sistemas.Prueba.ejemplo
#print axioms Sistemas.construir_existe
#print axioms Sistemas.completo
#print axioms Sistemas.solo_falso
#print axioms Sistemas.codigo_vacio
#print axioms Sistemas.varios
#print axioms Sistemas.no_vacio
#print axioms Sistemas.refinar_unico
#print axioms Sistemas.disjuntos
#print axioms Sistemas.asociativa
#print axioms Sistemas.separar
#print axioms Sistemas.intermedio_unico
#print axioms Sistemas.perdida
#print axioms Sistemas.busqueda
#print axioms Sistemas.coste
#print axioms Sistemas.enumeracion
#print axioms Sistemas.coste_arbitrario
#print axioms Sistemas.no_decisor
#print axioms Sistemas.tarde
#print axioms Sistemas.prefijo
#print axioms Sistemas.semidecision
#print axioms Sistemas.ejemplo_topo
#print axioms Pendientes.derivable
#print axioms Pendientes.inferior
#print axioms Pendientes.sin_lineal
#print axioms Pendientes.paso_valido
#print axioms Pendientes.compresion
#print axioms Pendientes.copia_exacta
#print axioms Pendientes.solida_incompleta
#print axioms Pendientes.incompatibilidad
#print axioms Pendientes.criterio_plan
#print axioms Pendientes.sin_selector
#print axioms Pendientes.ejecucion
#print axioms Pendientes.tiempo_lineal
#print axioms Pendientes.global_a_local
#print axioms Pendientes.olvidar_falla
#print axioms Tres.sig_iny
#print axioms Tres.posicion
#print axioms Tres.enlace
#print axioms Tres.acotada
#print axioms Tres.ciclo
#print axioms Tres.equivalencia
#print axioms Tres.salida
#print axioms Tres.barrido
#print axioms Tres.compara
#print axioms Tres.ticks
#print axioms Tres.gramatica
#print axioms Tres.exacto
#print axioms Tres.coste_arbol
#print axioms Tres.coste_total
#print axioms Tres.regla
#print axioms Tres.anotar
#print axioms Tres.extraer
#print axioms Tres.correspondencia
#print axioms Tres.opuesto
#print axioms Tres.extender
#print axioms Tres.puertas_validas
#print axioms Tres.solidez
#print axioms Tres.verificarSAT
#print axioms Tres.recorrido
#print axioms Tres.contenido
#print axioms Tres.largo
#print axioms Tres.elementos
#print axioms Tres.emisiones
#print axioms Tres.materializacion
#print axioms Tres.reduccion
#print axioms Auditoria.verificacion
#print axioms Auditoria.testigo
#print axioms Auditoria.alcance
#print axioms Auditoria.criterio
#print axioms Auditoria.obligacion
#print axioms Auditoria.omision
#print axioms Auditoria.cobertura_vacua
#print axioms Auditoria.uniforme
#print axioms Auditoria.cota_uniforme

/-!
# Tautologismo. Un modelo mínimo

Una totalidad es un predicado de pertenencia. El tipo fija el universo de
posibilidades. La lógica de Lean sirve para razonar sobre el modelo.
Dentro del modelo, la negación intercambia signos de evidencia.

Las equivalencias entre totalidades son puntuales. Ninguna operación
requiere escoger un representante, enumerar el dominio o decidir la pertenencia.
-/
namespace Tautologismo
universe u v w
abbrev Total (A : Type u) := A → Prop
variable {A : Type u} {B : Type v} {C : Type w}

def todo : Total A := fun _ => True
def misma (X Y : Total A) := ∀ a, X a ↔ Y a
def incluida (X Y : Total A) := ∀ a, X a → Y a

-- 1. La identidad expresa reflexividad. No proporciona un habitante.
theorem identidad (X : Total A) : X = X := rfl
theorem tautologia (X : Total A) : incluida X X := fun _ h => h

-- 2, 4 y 5. Una familia de componentes es a su vez una totalidad.
def reunir (F : Total (Total A)) : Total A := fun a => ∃ X, F X ∧ X a
def partes (X : Total A) : Total (Total A) := fun Y => incluida Y X

-- Reunir es la menor totalidad que contiene a todos los componentes.
theorem union_minima (F : Total (Total A)) (Y : Total A) :
    incluida (reunir F) Y ↔ ∀ X, F X → incluida X Y := by
  constructor
  · exact fun h X f a p => h a ⟨X,f,p⟩
  · rintro h a ⟨X,f,p⟩
    exact h X f a p

-- El objeto completo se recupera sin privilegiar una interpretación.
theorem recomponer (X : Total A) : misma (reunir (partes X)) X := by
  intro a
  constructor
  · rintro ⟨Y,h,p⟩
    exact h a p
  · exact fun p => ⟨X,tautologia X,p⟩

-- 6. Extrapolación mediante imagen y composición de relaciones.
def imagen (R : A → B → Prop) (X : Total A) : Total B :=
  fun b => ∃ a, X a ∧ R a b

def componer (R : A → B → Prop) (S : B → C → Prop) (a : A) (c : C) :=
  ∃ b, R a b ∧ S b c

theorem encadenar (R : A → B → Prop) (S : B → C → Prop) (X : Total A) :
    misma (imagen S (imagen R X)) (imagen (componer R S) X) := by
  intro c
  constructor
  · rintro ⟨b,⟨a,p,q⟩,r⟩
    exact ⟨a,p,b,q,r⟩
  · rintro ⟨a,p,b,q,r⟩
    exact ⟨b,⟨a,p,q⟩,r⟩

theorem imagen_union (R : A → B → Prop) (F : Total (Total A)) (b : B) :
    imagen R (reunir F) b ↔ ∃ X, F X ∧ imagen R X b := by
  constructor
  · rintro ⟨a,⟨X,h,p⟩,q⟩
    exact ⟨X,h,a,p,q⟩
  · rintro ⟨X,h,a,p,q⟩
    exact ⟨a,⟨X,h,p⟩,q⟩

-- Ejemplo. Dos cambios de polaridad inducen la relación identidad.
theorem dos_cambios (a b : Bool) :
    componer (fun x y => y = !x) (fun y z => z = !y) a b ↔ b = a := by
  constructor
  · rintro ⟨y,rfl,rfl⟩
    cases a <;> rfl
  · rintro rfl
    exact ⟨!b,rfl,by cases b <;> rfl⟩

/- 3. Semántica de cuatro valores de tipo Belnap–Dunn.
   Un valor es la totalidad de sus signos posibles. El signo true aporta
   apoyo y false aporta rechazo. Cada pertenencia es una proposición
   de Lean. El rechazo es independiente de la ausencia de apoyo. -/
abbrev Valor := Total Bool
def signos (p q : Prop) : Valor
  | true => p
  | false => q

def ambos : Valor := todo
def ninguno : Valor := fun _ => False
def positivo : Valor := signos True False
def negativo : Valor := signos False True

def negar (x : Valor) : Valor := fun b => x (!b)
def conj (x y : Valor) : Valor := signos (x true ∧ y true) (x false ∨ y false)
def disy (x y : Valor) : Valor := signos (x true ∨ y true) (x false ∧ y false)

theorem doble_negacion (x : Valor) : misma (negar (negar x)) x := by
  intro b; cases b <;> exact Iff.rfl

theorem de_morgan (x y : Valor) :
    misma (negar (conj x y)) (disy (negar x) (negar y)) := by
  intro b; cases b <;> exact Iff.rfl

-- Una proposición convencional aporta su prueba o su refutación.
def clasica (P : Prop) : Valor := signos P (¬ P)

theorem fidelidad (P : Prop) :
    (clasica P true ↔ P) ∧ (clasica P false ↔ ¬ P) ∧
    ¬ (clasica P true ∧ clasica P false) :=
  ⟨Iff.rfl,Iff.rfl,fun h => h.2 h.1⟩

-- Pertenecer a un espacio de hipótesis no hace verdadera la hipótesis.
theorem posibilidad : (todo : Total Prop) False ∧ ¬ False :=
  ⟨trivial,fun h => h⟩

-- Una pregunta convencional evaluada sobre la totalidad de mundos.
def observar (X : Total A) (P : A → Prop) : Valor :=
  imagen (fun a b => clasica (P a) b) X

theorem conflicto (X : Total A) (P : A → Prop) :
    (observar X P true ∧ observar X P false) ↔
    ∃ a b, X a ∧ X b ∧ P a ∧ ¬ P b ∧ a ≠ b := by
  constructor
  · rintro ⟨⟨a,h,p⟩,⟨b,k,q⟩⟩
    exact ⟨a,b,h,k,p,q,fun e => q (e ▸ p)⟩
  · rintro ⟨a,b,h,k,p,q,_⟩
    exact ⟨⟨a,h,p⟩,⟨b,k,q⟩⟩

-- Agregar antes de combinar puede perder la identidad de los mundos.
theorem dos_mundos :
    let P := fun b : Bool => b = true
    let x := observar todo P
    conj x (negar x) true ∧ ¬ observar todo (fun b => P b ∧ ¬ P b) true := by
  intro P x
  constructor
  · exact ⟨⟨true,trivial,rfl⟩,⟨false,trivial,fun e => Bool.noConfusion e⟩⟩
  · rintro ⟨b,_,h⟩
    exact h.2 h.1

/- Consecuencia semántica. Una valoración asigna totalidades de signos
   a los átomos. Una conclusión se sigue si conserva el apoyo en toda
   valoración que apoya todas las premisas, incluso las conflictivas. -/
abbrev Enunciado (A : Type u) := (A → Valor) → Valor
def implica (G : Total (Enunciado A)) (q : Enunciado A) :=
  ∀ v, (∀ p, G p → p v true) → q v true

def par (p q : Enunciado A) : Total (Enunciado A) :=
  fun r => r = p ∨ r = q

theorem introduccion (p q : Enunciado A) :
    implica (par p q) (fun v => conj (p v) (q v)) :=
  fun _ h => ⟨h p (.inl rfl),h q (.inr rfl)⟩

-- Dos átomos. El primero tiene ambos signos y el segundo solo rechazo.
theorem no_explosion :
    ¬ implica (par (fun v : Bool → Valor => v true)
                   (fun v => negar (v true))) (fun v => v false) := by
  intro h
  let v : Bool → Valor := fun b => if b then ambos else negativo
  apply h v
  rintro p (rfl | rfl) <;> exact trivial

/- 7. Autorreferencia tipada. Un sistema de ecuaciones sobre sus propios
   valores se interpreta por la totalidad de sus soluciones. Una ecuación
   puede volver a mencionar el mismo índice. No se postula un predicado
   universal de verdad ni la existencia de soluciones para toda ecuación. -/
def modelos (reglas : A → Enunciado A) : Total (A → Valor) :=
  fun v => ∀ i, misma (v i) (reglas i v)

-- El enunciado único dice «mi valor es mi propia negación».
def circular : Unit → Enunciado Unit := fun i v => negar (v i)

theorem punto_fijo (v : Unit → Valor) :
    modelos circular v ↔ (v () true ↔ v () false) := by
  constructor
  · exact fun h => h () true
  · intro h i b
    cases i
    cases b
    · exact h.symm
    · exact h

theorem autorreferencia :
    modelos circular (fun _ => ambos) ∧ modelos circular (fun _ => ninguno) ∧
    ¬ modelos circular (fun _ => positivo) ∧ ¬ modelos circular (fun _ => negativo) :=
  ⟨(punto_fijo _).mpr Iff.rfl,(punto_fijo _).mpr Iff.rfl,
   fun h => (h () true).mp trivial,fun h => (h () false).mp trivial⟩

end Tautologismo
#print axioms Tautologismo.identidad
#print axioms Tautologismo.tautologia
#print axioms Tautologismo.union_minima
#print axioms Tautologismo.recomponer
#print axioms Tautologismo.encadenar
#print axioms Tautologismo.imagen_union
#print axioms Tautologismo.dos_cambios
#print axioms Tautologismo.doble_negacion
#print axioms Tautologismo.de_morgan
#print axioms Tautologismo.fidelidad
#print axioms Tautologismo.posibilidad
#print axioms Tautologismo.conflicto
#print axioms Tautologismo.dos_mundos
#print axioms Tautologismo.introduccion
#print axioms Tautologismo.no_explosion
#print axioms Tautologismo.punto_fijo
#print axioms Tautologismo.autorreferencia

namespace Aplicacion
open Tautologismo Auditoria Reconstruccion Tres
variable {m n : Nat} (F : Formula m n) (B : Nat) (L : List (Cert m n))

/- Se reúnen TODOS los componentes del espacio de certificados.
   Una consulta admite apoyo y rechazo. Solo el apoyo expresa existencia.
   El rechazo indica un contraejemplo individual, no ausencia de apoyo. -/
def universo (m n : Nat) : Total (Cert m n) := reunir (partes todo)

theorem apoyo (P : Cert m n → Prop) :
    observar (universo m n) P true ↔ existe P := by
  constructor
  · rintro ⟨w,_,p⟩; exact ⟨w,p⟩
  · rintro ⟨w,p⟩; exact ⟨w,(recomponer todo w).mpr trivial,p⟩

-- La totalidad de interpretaciones válidas se puede consultar sin seleccionar.
-- La uniformidad de C se conserva fuera de todos los cuantificadores de fórmula.
theorem cota_por_totalidades :
    LinearERBound ↔ ∃ C : Nat, ∀ {i j : Nat} (P : Formula i j),
      frecuencia P → ¬ sat P →
      observar (reunir (partes (valido P))) (corto (C*(i+j+1))) true := by
  rw [cota_uniforme]
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro i j P f u
    obtain ⟨w,v,b⟩ := h P f u
    exact ⟨w,(recomponer (valido P) w).mpr v,b⟩
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro i j P f u
    obtain ⟨w,v,b⟩ := h P f u
    exact ⟨w,(recomponer (valido P) w).mp v,b⟩

-- La observación sin filtro conserva toda la extensión, incluso si es vacía.
theorem sin_filtro :
    misma (reunir (partes (admisible F B))) (admisible F B) :=
  recomponer _

-- Con una lista, la condición precisa es conservar el apoyo de la
-- consulta conjunta. No exige observar todos los certificados.
theorem cobertura :
    CompleteObservation F B L ↔
    (observar (universo m n) (admisible F B) true ↔
     observar (universo m n) (observado F B L) true) := by
  rw [apoyo,apoyo]
  exact ⟨fun h => ⟨h,by rintro ⟨w,p,_⟩; exact ⟨w,p⟩⟩,fun h => h.mp⟩

-- Una refutación válida de una línea y un intento de tres líneas que
-- resuelve dos cláusulas vacías sobre un pivote ausente, con una variable.
def vaciaUno : Formula 1 1 := fun _ _ => none
def hoja : Arbol 1 1 0 := .entrada 0 vacia
def bueno : Cert 1 1 := ⟨0,fun i => Fin.elim0 i,hoja⟩
def malo : Cert 1 1 :=
  ⟨0,fun i => Fin.elim0 i,.res (0,true) vacia hoja hoja⟩

theorem apoyos_separados :
    frecuencia vaciaUno ∧
    (let a := observar (universo 1 1) (admisible vaciaUno 3)
     let b := observar (universo 1 1) (fun w => w ∈ [malo])
     a true ∧ a false ∧ conj a b true) ∧
    ¬ observar (universo 1 1) (observado vaciaUno 3 [malo]) true ∧
    ¬ CompleteObservation vaciaUno 3 [malo] := by
  have bien : admisible vaciaUno 3 bueno := (verificacion _ _ _).mp rfl
  have mal : ¬ admisible vaciaUno 3 malo :=
    fun h => Bool.noConfusion ((verificacion _ _ _).mpr h)
  have p := (apoyo (admisible vaciaUno 3)).mpr ⟨bueno,bien⟩
  have q := (apoyo (fun w : Cert 1 1 => w ∈ [malo])).mpr
    ⟨malo,List.mem_singleton.mpr rfl⟩
  have falta : ¬ existe (observado vaciaUno 3 [malo]) := by
    rintro ⟨w,h,k⟩
    have e := List.mem_singleton.mp k
    subst w
    exact mal h
  refine ⟨?_,⟨p,⟨malo,(recomponer todo malo).mpr trivial,mal⟩,p,q⟩,
    fun h => falta ((apoyo _).mp h),fun h => falta (h ⟨bueno,bien⟩)⟩
  intro v
  refine ⟨fun _ => 0,?_⟩
  rintro x y ⟨b,h⟩
  contradiction

-- Incluso la totalidad de testigos válidos puede no apoyar una cota dada.
-- Este caso B=0 no refuta la existencia de otra constante uniforme.
theorem presupuesto_cero :
    ¬ sat contradiccion ∧ existe (valido contradiccion) ∧
    ¬ observar (reunir (partes (valido contradiccion))) (corto 0) true := by
  obtain ⟨w,v,_⟩ := omision.2.1
  refine ⟨cobertura_vacua.2.1,⟨w,v⟩,?_⟩
  rintro ⟨z,h,k⟩
  exact cobertura_vacua.2.2 ⟨z,(recomponer _ z).mp h,k⟩
end Aplicacion

#print axioms Aplicacion.apoyo
#print axioms Aplicacion.cota_por_totalidades
#print axioms Aplicacion.sin_filtro
#print axioms Aplicacion.cobertura
#print axioms Aplicacion.apoyos_separados
#print axioms Aplicacion.presupuesto_cero
namespace ProofOfVagueness
open Tautologismo
universe u
variable {A B : Type u}

/- Sintaxis. Un término es un objeto abstracto con un tipo de resultados.
   unir suma alternativas. ligar impone una relación entre dos componentes.
   proyectar admite relaciones multivaluadas y también parciales. -/
inductive Objeto : Type u → Type (u+1) where
  | base {A} (P : Total A) : Objeto A
  | unir {A} (X Y : Objeto A) : Objeto A
  | ligar {A B} (X : Objeto A) (Y : Objeto B) (R : A → B → Prop) : Objeto (A × B)
  | proyectar {A B} (X : Objeto A) (R : A → B → Prop) : Objeto B

open Objeto
def mundos : {A : Type u} → Objeto A → Total A
  | _, .base P => P
  | _, .unir X Y => fun a => mundos X a ∨ mundos Y a
  | _, .ligar X Y R => fun z => mundos X z.1 ∧ mundos Y z.2 ∧ R z.1 z.2
  | _, .proyectar X R => imagen R (mundos X)

def vale (X : Objeto A) (P : Total A) := ∀ a, mundos X a → P a
def posible (X : Objeto A) (P : Total A) := ∃ a, mundos X a ∧ P a

/- Juicio universal. La regla enlace permite que la prueba derecha dependa
   de un valor izquierdo arbitrario y de lo demostrado sobre él. Ninguna
   regla toma como premisa la validez semántica del objetivo. -/
inductive Debe : {A : Type u} → Objeto A → Total A → Prop where
  | dato {A} (P : Total A) : Debe (base P) P
  | paso {A} {X : Objeto A} {P Q} :
      Debe X P → (∀ a, P a → Q a) → Debe X Q
  | conj {A} {X : Objeto A} {P Q} :
      Debe X P → Debe X Q → Debe X (fun a => P a ∧ Q a)
  | casos {A} {X Y : Objeto A} {P} :
      Debe X P → Debe Y P → Debe (unir X Y) P
  | enlace {A B} {X : Objeto A} {Y : Objeto B} {R : A → B → Prop}
      {P : Total A} {Q : Total (A × B)} :
      Debe X P → (∀ a, P a → Debe Y (fun b => R a b → Q (a,b))) →
      Debe (ligar X Y R) Q
  | imagen {A B} {X : Objeto A} {R : A → B → Prop} {Q : Total B} :
      Debe X (fun a => ∀ b, R a b → Q b) → Debe (proyectar X R) Q

/- Juicio existencial. Enlace e imagen conservan la identidad del testigo.
   La regla comun solo combina propiedades en un mismo mundo. -/
inductive Puede : {A : Type u} → Objeto A → Total A → Prop where
  | dato {A} {P : Total A} (a : A) : P a → Puede (base P) (fun x => x = a)
  | paso {A} {X : Objeto A} {P Q} :
      Puede X P → (∀ a, P a → Q a) → Puede X Q
  | izq {A} {X Y : Objeto A} {P} : Puede X P → Puede (unir X Y) P
  | der {A} {X Y : Objeto A} {P} : Puede Y P → Puede (unir X Y) P
  | enlace {A B} {X : Objeto A} {Y : Objeto B} {R : A → B → Prop} {a b} :
      Puede X (fun x => x = a) → Puede Y (fun y => y = b) → R a b →
      Puede (ligar X Y R) (fun z => z = (a,b))
  | imagen {A B} {X : Objeto A} {R : A → B → Prop} {a b} :
      Puede X (fun x => x = a) → R a b → Puede (proyectar X R) (fun y => y = b)
  | comun {A} {X : Objeto A} {P Q} :
      Puede X P → Debe X Q → Puede X (fun a => P a ∧ Q a)

variable {X : Objeto A} {P Q : Total A}

theorem solidez_debe (d : Debe X P) : vale X P := by
  induction d with
  | dato _ => exact fun _ h => h
  | paso _ f ih => exact fun a h => f a (ih a h)
  | conj _ _ i j => exact fun a h => ⟨i a h,j a h⟩
  | casos _ _ i j =>
    rintro a (h | h)
    · exact i a h
    · exact j a h
  | enlace _ _ i j =>
    rintro ⟨a,b⟩ ⟨h,k,r⟩
    exact j a (i a h) b k r
  | imagen _ i =>
    rintro b ⟨a,h,r⟩
    exact i a h b r

theorem solidez_puede (d : Puede X P) : posible X P := by
  induction d with
  | dato a h => exact ⟨a,h,rfl⟩
  | paso _ f i =>
    obtain ⟨a,h,p⟩ := i
    exact ⟨a,h,f a p⟩
  | izq _ i =>
    obtain ⟨a,h,p⟩ := i
    exact ⟨a,.inl h,p⟩
  | der _ i =>
    obtain ⟨a,h,p⟩ := i
    exact ⟨a,.inr h,p⟩
  | enlace _ _ r i j =>
    obtain ⟨a,h,rfl⟩ := i
    obtain ⟨b,k,rfl⟩ := j
    exact ⟨(a,b),⟨h,k,r⟩,rfl⟩
  | imagen _ r i =>
    obtain ⟨a,h,rfl⟩ := i
    exact ⟨_,⟨a,h,r⟩,rfl⟩
  | comun _ d i =>
    obtain ⟨a,h,p⟩ := i
    exact ⟨a,h,p,solidez_debe d a h⟩

-- Identidad tautológica derivada por recursión, incluso para X vacío.
-- mundos X es el invariante más fuerte del objeto.
theorem identidad (T : Objeto A) : Debe T (mundos T) := by
  induction T with
  | base P => exact .dato P
  | unir X Y i j =>
    exact .casos (.paso i (fun _ h => Or.inl h)) (.paso j (fun _ h => Or.inr h))
  | ligar X Y R i j =>
    exact .enlace i (fun _ h => .paso j (fun _ k r => ⟨h,k,r⟩))
  | proyectar X R i =>
    exact .imagen (.paso i (fun a h _ r => ⟨a,h,r⟩))

-- Cada mundo de la semántica se conserva en el cálculo.
theorem conservar (T : Objeto A) (a : A) (h : mundos T a) :
    Puede T (fun x => x = a) := by
  induction T with
  | base _ => exact .dato a h
  | unir X Y i j =>
    rcases h with p | p
    · exact .izq (i a p)
    · exact .der (j a p)
  | ligar X Y R i j => exact .enlace (i a.1 h.1) (j a.2 h.2.1) h.2.2
  | proyectar X R i =>
    obtain ⟨b,p,r⟩ := h
    exact .imagen (i b p) r

-- Completitud relativa a las implicaciones locales demostrables en Lean.
-- No implica que exista un algoritmo de decisión para predicados arbitrarios.
theorem completo_debe (h : vale X P) : Debe X P :=
  .paso (identidad X) h

theorem completo_puede (h : posible X P) : Puede X P := by
  obtain ⟨a,m,p⟩ := h
  exact .paso (conservar X a m) (fun _ e => e.symm ▸ p)

/- Puente con el tautologismo. Los signos son independientes. No tener
   apoyo de P y tener apoyo de su negación son condiciones distintas. -/
def evidencia (T : Objeto A) (F : Total A) := observar (mundos T) F

theorem signos_derivables :
    (evidencia X P true ↔ Puede X P) ∧
    (evidencia X P false ↔ Puede X (fun a => ¬ P a)) :=
  ⟨⟨completo_puede,solidez_puede⟩,⟨completo_puede,solidez_puede⟩⟩

-- La incompatibilidad se localiza en interpretaciones diferentes.
theorem separar (p : Puede X P) (q : Puede X (fun a => ¬ P a)) :
    ∃ a b, mundos X a ∧ mundos X b ∧ P a ∧ ¬ P b ∧ a ≠ b := by
  obtain ⟨a,h,u⟩ := solidez_puede p
  obtain ⟨b,k,v⟩ := solidez_puede q
  exact ⟨a,b,h,k,u,v,fun e => v (e ▸ u)⟩

theorem incompatible (d : Debe X P) : ¬ Puede X (fun a => ¬ P a) := by
  intro h
  obtain ⟨a,m,q⟩ := solidez_puede h
  exact q (solidez_debe d a m)

-- Una conclusión convencional independiente del mundo exige no vacuidad.
def Habitado (T : Objeto A) := Puede T todo

theorem concluir {S : Prop} (h : Habitado X) (d : Debe X (fun _ => S)) : S := by
  obtain ⟨a,m,_⟩ := solidez_puede h
  exact solidez_debe d a m

-- Esta condición es también necesaria para exportar TODAS las constantes.
theorem criterio_exportacion :
    (∀ S : Prop, Debe X (fun _ => S) → S) ↔ Habitado X := by
  constructor
  · intro regla
    apply regla (Habitado X)
    exact .paso (identidad X) (fun a m => .paso (conservar X a m) (fun _ _ => trivial))
  · exact fun h _ d => concluir h d

-- Concretización de una observación. La salida puede ser única aun
-- cuando las interpretaciones de entrada difieren.
def Determina (T : Objeto A) (f : A → B) (b : B) :=
  Habitado T ∧ Debe T (fun a => f a = b)

theorem unica_salida {f : A → B} {b c : B}
    (h : Determina X f b) (k : Determina X f c) : b = c :=
  concluir h.1 (.paso (.conj h.2 k.2) (fun _ e => e.1.symm.trans e.2))

-- Si dos entradas cualesquiera concuerdan, la no vacuidad basta para
-- demostrar existencia en Prop. No se obtiene un selector computable.
theorem concretizar (f : A → B) (h : Habitado X)
    (acuerdo : Debe (ligar X X (fun _ _ => True)) (fun z => f z.1 = f z.2)) :
    ∃ b, Determina X f b ∧ ∀ c, Determina X f c → c = b := by
  obtain ⟨a,m,_⟩ := solidez_puede h
  have d : Determina X f (f a) :=
    ⟨h,.paso (identidad X) (fun x p => solidez_debe acuerdo (x,a) ⟨p,m,trivial⟩)⟩
  exact ⟨f a,d,fun _ k => unica_salida k d⟩

-- Dato efectivo. Se puede devolver una salida ya certificada sin
-- almacenar ni inspeccionar ningún representante del objeto de entrada.
structure Resultado (T : Objeto A) (f : A → B) where
  valor : B
  prueba : Determina T f valor

namespace Ejemplos

def fijo (b : Bool) : Objeto Bool := base (fun a => a = b)
def bit : Objeto Bool := unir (fijo true) (fijo false)

theorem si : Puede bit (fun a => a = true) := .izq (.dato true rfl)
theorem no : Puede bit (fun a => a = false) := .der (.dato false rfl)

theorem superposicion :
    Puede bit (fun a => a = true) ∧ Puede bit (fun a => ¬ a = true) :=
  ⟨si,.paso no (fun _ h e => Bool.noConfusion (h.symm.trans e))⟩

-- El apoyo a ambos signos no autoriza una conclusión arbitraria.
theorem no_explosion :
    ¬ (∀ Q : Total Bool, Puede bit (fun a => a = true) →
      Puede bit (fun a => ¬ a = true) → Puede bit Q) := by
  intro regla
  obtain ⟨_,_,f⟩ := solidez_puede (regla (fun _ => False) si superposicion.2)
  exact f

theorem no_mezclar : ¬ Puede bit (fun a => a = true ∧ a = false) := by
  intro d
  obtain ⟨_,_,h,k⟩ := solidez_puede d
  exact Bool.noConfusion (h.symm.trans k)

-- Ejemplo recursivo. Dos bits comparten valor. La salida informa de
-- si coinciden. La derivación universal no elige true ni false.
def parIgual := ligar bit bit Eq
def coincide (z : Bool × Bool) : Bool := decide (z.1 = z.2)
def salida := proyectar parIgual (fun z b => b = coincide z)

theorem alternativas :
    Puede parIgual (fun z => z = (true,true)) ∧
    Puede parIgual (fun z => z = (false,false)) :=
  ⟨.enlace si si rfl,.enlace no no rfl⟩

theorem acuerdo : Debe parIgual (fun z => z.1 = z.2) :=
  .enlace (identidad bit) (fun _ _ => .paso (identidad bit) (fun _ _ e => e))

theorem salida_cierta : Debe salida (fun b => b = true) :=
  .imagen (.paso acuerdo (fun _ e _ r => r.trans (decide_eq_true e)))

theorem salida_posible : Puede salida (fun b => b = true) :=
  .imagen alternativas.1 rfl

def resultado : Resultado salida id :=
  ⟨true,.paso salida_posible (fun _ _ => trivial),salida_cierta⟩

theorem lectura : resultado.valor = true := rfl

-- Se pierde la correlación si se combinan los mismos dominios libremente.
def libres := ligar bit bit (fun _ _ => True)

theorem sin_correlacion : ¬ ∃ b, Determina libres coincide b := by
  rintro ⟨b,_,d⟩
  have i : Puede libres (fun z => z = (true,true)) := .enlace si si trivial
  have j : Puede libres (fun z => z = (true,false)) := .enlace si no trivial
  obtain ⟨_,h,rfl⟩ := solidez_puede i
  obtain ⟨_,k,rfl⟩ := solidez_puede j
  have a : true = b := solidez_debe d (true,true) h
  have c : false = b := solidez_debe d (true,false) k
  exact Bool.noConfusion (a.trans c.symm)

-- Dos componentes habitados pueden carecer de combinación compatible.
def imposible := ligar (fijo true) (fijo false) Eq

theorem vacuidad : Debe imposible (fun _ => False) ∧ ¬ Habitado imposible := by
  have d : Debe imposible (fun _ => False) :=
    .enlace (.dato _) (fun _ h => .paso (.dato _)
      (fun _ k e => Bool.noConfusion (h.symm.trans (e.trans k))))
  exact ⟨d,fun h => concluir h d⟩

end Ejemplos
end ProofOfVagueness

-- Auditoría de todas las demostraciones.
#print axioms ProofOfVagueness.solidez_debe
#print axioms ProofOfVagueness.solidez_puede
#print axioms ProofOfVagueness.identidad
#print axioms ProofOfVagueness.conservar
#print axioms ProofOfVagueness.completo_debe
#print axioms ProofOfVagueness.completo_puede
#print axioms ProofOfVagueness.signos_derivables
#print axioms ProofOfVagueness.separar
#print axioms ProofOfVagueness.incompatible
#print axioms ProofOfVagueness.concluir
#print axioms ProofOfVagueness.criterio_exportacion
#print axioms ProofOfVagueness.unica_salida
#print axioms ProofOfVagueness.concretizar
#print axioms ProofOfVagueness.Ejemplos.si
#print axioms ProofOfVagueness.Ejemplos.no
#print axioms ProofOfVagueness.Ejemplos.superposicion
#print axioms ProofOfVagueness.Ejemplos.no_explosion
#print axioms ProofOfVagueness.Ejemplos.no_mezclar
#print axioms ProofOfVagueness.Ejemplos.alternativas
#print axioms ProofOfVagueness.Ejemplos.acuerdo
#print axioms ProofOfVagueness.Ejemplos.salida_cierta
#print axioms ProofOfVagueness.Ejemplos.salida_posible
#print axioms ProofOfVagueness.Ejemplos.lectura
#print axioms ProofOfVagueness.Ejemplos.sin_correlacion
#print axioms ProofOfVagueness.Ejemplos.vacuidad

namespace AuditoriaPoV
open ProofOfVagueness ProofOfVagueness.Objeto Auditoria Tres Reconstruccion
variable {m n : Nat} (F : Formula m n) (B : Nat) (L : List (Cert m n))

-- Todos los certificados válidos y su subespacio con presupuesto.
def validos := base (valido F)
def acotados := base (admisible F B)

-- Esta derivación es incondicional, incluso con un espacio vacío.
theorem pasan : Debe (acotados F B) (fun w => verificar F B w = true) :=
  .paso (.dato _) (fun w h => (verificacion F B w).mpr h)

-- Una misma constante para todas las instancias. La equivalencia identifica
-- la carga de prueba, sin construir la constante ni probar la posibilidad.
theorem obligacion_lineal :
    LinearERBound ↔ ∃ C : Nat, ∀ {i j : Nat} (P : Formula i j),
      frecuencia P → ¬ sat P → Puede (validos P) (corto (C*(i+j+1))) := by
  rw [cota_uniforme]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun {_ _} P f u => completo_puede (h P f u)⟩
  · rintro ⟨C,h⟩
    exact ⟨C,fun {_ _} P f u => solidez_puede (h P f u)⟩

-- Una vía suficiente para demostrar la cota: existencia sin cota y
-- una transformación con garantía uniforme de tamaño y validez.
-- La transformación y sus garantías se exigen como datos explícitos.
theorem por_compresion (C : Nat)
    (ex : ∀ {i j} (P : Formula i j), frecuencia P → ¬ sat P → Habitado (validos P))
    (comprimir : ∀ {i j}, Formula i j → Cert i j → Cert i j)
    (garantia : ∀ {i j} (P : Formula i j), frecuencia P →
      Debe (validos P) (fun w => admisible P (C*(i+j+1)) (comprimir P w))) :
    LinearERBound := by
  apply cota_uniforme.mpr
  refine ⟨C,?_⟩
  intro i j P f u
  exact concluir (ex P f u) (.paso (garantia P f) (fun w h => ⟨comprimir P w,h⟩))

-- CompleteObservation exige que una posibilidad sobreviva al filtro.
theorem obligacion_observacion :
    CompleteObservation F B L ↔
    (Habitado (acotados F B) → Puede (acotados F B) (fun w => w ∈ L)) := by
  constructor
  · intro h d
    obtain ⟨w,a,_⟩ := solidez_puede d
    exact completo_puede (h ⟨w,a⟩)
  · rintro h ⟨w,a⟩
    exact solidez_puede (h (completo_puede ⟨w,a,trivial⟩))

-- Basta transportar cada testigo a uno observado. Puede cambiar su identidad.
theorem por_transporte (f : Cert m n → Cert m n)
    (preserva : Debe (acotados F B) (fun w => admisible F B (f w)))
    (incluye : Debe (acotados F B) (fun w => f w ∈ L)) :
    CompleteObservation F B L := by
  apply (obligacion_observacion F B L).mpr
  intro h
  apply completo_puede
  exact concluir h (.paso (.conj preserva incluye) (fun w p => ⟨f w,p⟩))

-- Aplicación de concretizar. La uniformidad del veredicto sobre el
-- subespacio admisible no informa de si la lista lo intersecta.
theorem veredicto (h : Habitado (acotados F B)) :
    Determina (acotados F B) (verificar F B) true ∧
    ∀ b, Determina (acotados F B) (verificar F B) b → b = true := by
  have d := pasan F B
  have a : Debe (ligar (acotados F B) (acotados F B) (fun _ _ => True))
      (fun z => verificar F B z.1 = verificar F B z.2) :=
    .enlace d (fun _ x => .paso d (fun _ y _ => x.trans y.symm))
  obtain ⟨b,_,u⟩ := concretizar (verificar F B) h a
  have e := u true ⟨h,d⟩
  exact ⟨⟨h,d⟩,fun c p => (u c p).trans e.symm⟩

open Aplicacion
-- Misma fórmula, presupuesto y veredicto, distinto observador.
theorem listas_distintas :
    frecuencia vaciaUno ∧ ¬ sat vaciaUno ∧
    Determina (acotados vaciaUno 3) (verificar vaciaUno 3) true ∧
    CompleteObservation vaciaUno 3 [bueno] ∧
    ¬ CompleteObservation vaciaUno 3 [malo] := by
  have a : admisible vaciaUno 3 bueno := (verificacion _ _ _).mp rfl
  have h : Habitado (acotados vaciaUno 3) := completo_puede ⟨bueno,a,trivial⟩
  refine ⟨apoyos_separados.1,solidez _ bueno.D bueno.t ((exacto _ _ _).mpr a.1),
    (veredicto _ _ h).1,?_,apoyos_separados.2.2.2⟩
  exact por_transporte _ _ _ (fun _ => bueno)
    (.paso (.dato _) (fun _ _ => a))
    (.paso (.dato _) (fun _ _ => List.mem_singleton.mpr rfl))

-- Con B = 0 hay validez universal y cobertura vacua. Falta precisamente
-- la premisa de concluir y concretizar. No se excluyen otras cotas.
theorem sin_habitante :
    ¬ sat contradiccion ∧ CompleteObservation contradiccion 0 [] ∧
    Debe (acotados contradiccion 0) (fun _ => False) ∧
    ¬ Habitado (acotados contradiccion 0) := by
  have d : Debe (acotados contradiccion 0) (fun _ => False) :=
    .paso (.dato _) (fun w a => cobertura_vacua.2.2 ⟨w,a⟩)
  exact ⟨cobertura_vacua.2.1,cobertura_vacua.1,d,fun h => concluir h d⟩

-- El sistema auxiliar de Pendientes permite separar existencia arbitraria
-- y cota lineal en abstracto. No es el cálculo de resolución extendida.
open Sistemas Sistemas.Prueba Pendientes
def pruebas (n : Nat) := Objeto.base (fun p : Prueba Nat => valida inicio doble p ∧ p.fin = n)

theorem existencia_sin_cota :
    (∀ n, Habitado (pruebas n)) ∧
    ¬ ∃ C : Nat, ∀ n, Puede (pruebas n) (fun p => p.tam ≤ C*(n+1)) := by
  refine ⟨fun n => completo_puede ⟨arbol n,derivable n,trivial⟩,?_⟩
  rintro ⟨C,h⟩
  apply sin_lineal
  refine ⟨C,?_⟩
  intro n
  obtain ⟨p,⟨v,e⟩,k⟩ := solidez_puede (h n)
  exact ⟨p,v,e,k⟩
end AuditoriaPoV
#print axioms AuditoriaPoV.pasan
#print axioms AuditoriaPoV.obligacion_lineal
#print axioms AuditoriaPoV.por_compresion
#print axioms AuditoriaPoV.obligacion_observacion
#print axioms AuditoriaPoV.por_transporte
#print axioms AuditoriaPoV.veredicto
#print axioms AuditoriaPoV.listas_distintas
#print axioms AuditoriaPoV.sin_habitante
#print axioms AuditoriaPoV.existencia_sin_cota

namespace Light
open PoV Auditoria Tres Reconstruccion
variable {m n : Nat} (F : Formula m n) (B : Nat)

/- Alcance de la lectura. Los archivos previos llaman a las obligaciones
   LinearERBound y CompleteObservation. No se atribuyen a Light otras leyes.

   El certificado es una incógnita sujeta a dos requisitos. Formularlos
   define el problema de modelos y no afirma que tenga solución. -/
def certificado : Especificacion (Cert m n) where
  Indice := Bool
  ley
    | true => valido F
    | false => corto B

theorem certificado_solido :
    Debe (certificado F B) (fun _ => ¬ sat F) :=
  .paso (Debe.supuesto (E := certificado F B) true) (fun w h =>
    Tres.solidez F w.D w.t ((exacto F w.D w.t).mpr h))

theorem modelos_cert :
    Habitada (certificado F B) ↔ existe (admisible F B) := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.val,w.property true,w.property false⟩
  · rintro ⟨w,h,k⟩
    refine ⟨⟨w,?_⟩⟩
    intro i
    cases i
    · exact k
    · exact h

-- El cuantificador sobre C precede a las dimensiones y a la fórmula.
-- Esta equivalencia NO demuestra la existencia de C.
theorem deuda_lineal :
    LinearERBound ↔ ∃ C : Nat, ∀ {i j : Nat} (P : Formula i j),
      frecuencia P → ¬ sat P → Habitada (certificado P (C*(i+j+1))) := by
  rw [cota_uniforme]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun {_ _} P f u => (modelos_cert P _).mpr (h P f u)⟩
  · rintro ⟨C,h⟩
    exact ⟨C,fun {_ _} P f u => (modelos_cert P _).mp (h P f u)⟩

/- Dos cajas negras. Contratos justificados por Auditoria.verificacion
   y Sistemas.busqueda. El observador solo responde sobre su lista.
   No se impone ninguna regla de generación de esa lista. -/
abbrev Test (m n : Nat) := Cert m n → Bool
structure Vista (m n : Nat) where
  lista : List (Cert m n)
  consulta : Test m n → Bool

def verificador : Especificacion (Test m n) :=
  ⟨Unit,fun _ v => ∀ w, v w = true ↔ admisible F B w⟩

def observador (i j : Nat) : Especificacion (Vista i j) :=
  ⟨Unit,fun _ o => ∀ v, o.consulta v = true ↔ ∃ w, w ∈ o.lista ∧ v w = true⟩

def sistema := juntar (verificador F B) (observador m n) (fun _ _ => True)
def exito (s : Test m n × Vista m n) := s.2.consulta s.1 = true

-- Solo aquí se usan testigos ya disponibles. Toda lista está permitida.
theorem realizable (L : List (Cert m n)) :
    Puede (sistema F B) (fun s => s.2.lista = L) := by
  refine ⟨⟨(verificar F B,⟨L,fun v => (Sistemas.buscar v L).1⟩),?_⟩,rfl⟩
  rintro (_ | _ | _)
  · exact verificacion F B
  · exact fun v => Sistemas.busqueda v L
  · exact trivial

theorem habitado : Habitada (sistema F B) := by
  obtain ⟨s,_⟩ := realizable F B []
  exact ⟨s⟩

-- Deducción modular. No se inspecciona el código de las cajas.
theorem alcance_real :
    Debe (sistema F B) (fun s => exito s ↔ existe (observado F B s.2.lista)) := by
  refine composicion (.supuesto ()) (.supuesto ()) ?_
  intro v o hv ho _
  constructor
  · intro h
    obtain ⟨w,l,p⟩ := (ho v).mp h
    exact ⟨w,(hv w).mp p,l⟩
  · rintro ⟨w,p,l⟩
    exact (ho v).mpr ⟨w,l,(hv w).mpr p⟩

theorem sin_falsos_positivos :
    Debe (sistema F B) (fun s => exito s → ¬ sat F) := by
  refine .paso (alcance_real F B) ?_
  intro s h e
  obtain ⟨w,p,_⟩ := h.mp e
  have existeModelo := (modelos_cert F B).mpr ⟨w,p⟩
  exact exportacion.mpr existeModelo _ (certificado_solido F B)

-- Necesidad y suficiencia de las dos premisas para el éxito en UNSAT.
theorem faltantes :
    Debe (sistema F B) (fun s =>
      ((¬ sat F) ↔ exito s) ↔
      ((¬ sat F → Habitada (certificado F B)) ∧ CompleteObservation F B s.2.lista)) := by
  refine .paso (alcance_real F B) ?_
  intro s h
  rw [h,modelos_cert,← alcance]
  exact criterio F B s.2.lista

-- Una instancia admisible, dos modelos de la misma especificación.
open Aplicacion
theorem dos_modelos :
    Puede (sistema vaciaUno 3) (fun s => exito s ∧ CompleteObservation vaciaUno 3 s.2.lista) ∧
    Puede (sistema vaciaUno 3) (fun s => ¬ exito s ∧ ¬ CompleteObservation vaciaUno 3 s.2.lista) := by
  obtain ⟨a,ha⟩ := realizable vaciaUno 3 [bueno]
  obtain ⟨b,hb⟩ := realizable vaciaUno 3 [malo]
  have pos := AuditoriaPoV.listas_distintas.2.2.2.1
  have neg := AuditoriaPoV.listas_distintas.2.2.2.2
  have p : CompleteObservation vaciaUno 3 a.val.2.lista := ha.symm ▸ pos
  have q : ¬ CompleteObservation vaciaUno 3 b.val.2.lista := hb.symm ▸ neg
  have w : existe (admisible vaciaUno 3) :=
    ⟨bueno,(verificacion _ _ _).mp rfl⟩
  refine ⟨⟨a,(PoV.solidez (alcance_real _ _) a).mpr (p w),p⟩,⟨b,?_,q⟩⟩
  exact fun e => q (fun _ => (PoV.solidez (alcance_real _ _) b).mp e)

theorem cobertura_no_derivable :
    ¬ Debe (sistema vaciaUno 3) (fun s => CompleteObservation vaciaUno 3 s.2.lista) := by
  obtain ⟨b,_,neg⟩ := dos_modelos.2
  exact fun d => neg (PoV.solidez d b)

-- Incluso si se concede la cota global, se puede omitir toda la lista
-- para cada presupuesto que realmente contenga un certificado.
theorem omision_con_cota (h : Habitada (certificado F B)) :
    Puede (sistema F B) (fun s => ¬ CompleteObservation F B s.2.lista) := by
  obtain ⟨s,e⟩ := realizable F B []
  refine ⟨s,?_⟩
  change ¬ CompleteObservation F B s.val.2.lista
  rw [e]
  intro c
  obtain ⟨w,_,l⟩ := c ((modelos_cert F B).mp h)
  contradiction

-- El sistema puede estar habitado cuando el certificado no lo está.
theorem vacuidad :
    Habitada (sistema contradiccion 0) ∧ ¬ sat contradiccion ∧
    ¬ Habitada (certificado contradiccion 0) ∧
    Debe (sistema contradiccion 0) (fun s => CompleteObservation contradiccion 0 s.2.lista) :=
  ⟨habitado _ _,cobertura_vacua.2.1,
   fun h => cobertura_vacua.2.2 ((modelos_cert _ _).mp h),
   .paso (PoV.identidad _) (fun _ _ e => (cobertura_vacua.2.2 e).elim)⟩
end Light
#print axioms Light.certificado_solido
#print axioms Light.modelos_cert
#print axioms Light.deuda_lineal
#print axioms Light.realizable
#print axioms Light.habitado
#print axioms Light.alcance_real
#print axioms Light.sin_falsos_positivos
#print axioms Light.faltantes
#print axioms Light.dos_modelos
#print axioms Light.cobertura_no_derivable
#print axioms Light.omision_con_cota
#print axioms Light.vacuidad


/-!
# Lectura axiomática del argumento original

La respuesta de Mathematics Stack Exchange propone razonar a partir de las
leyes de un objeto, independientemente de su representación concreta.

La descripción de Light propone un analizador de grafos para 3-3-CNF,
refutaciones ER arbóreas, una gramática con tipos de producción acotados,
restricciones locales de precedencia y un DAG. También propone compresión
lineal de las refutaciones y coste cuadrático para el análisis.

No se especifican las reglas concretas ni se prueba su cobertura. Estas
últimas afirmaciones son objetivos, no leyes demostradas. Se preserva la
ambigüedad de la representación y no se introduce un algoritmo de búsqueda.
-/
namespace LightAxiomatico
universe u v

-- Una interpretación de las leyes no fija la representación del objeto.
-- El transporte solo exige que las leyes correspondientes se preserven.
variable {A : Type u} {B : Type v}

def PreservaLeyes (E : PoV.Especificacion A)
    (D : PoV.Especificacion B) (f : A → B) : Prop :=
  ∀ a, PoV.satisface E a → PoV.satisface D (f a)

theorem transporte_modelo (E : PoV.Especificacion A)
    (D : PoV.Especificacion B) (f : A → B)
    (h : PreservaLeyes E D f) (m : PoV.Modelo E) :
    PoV.satisface D (f m.val) :=
  h m.val m.property

-- El mismo teorema abstracto vale en toda representación que satisfaga
-- las leyes, sin conocer el código ni elegir una implementación canónica.
theorem independencia_de_representacion (E : PoV.Especificacion A)
    (D : PoV.Especificacion B) (f : A → B)
    (h : PreservaLeyes E D f) (Q : B → Prop)
    (d : PoV.Debe D Q) : PoV.Debe E (fun a => Q (f a)) := by
  apply PoV.completitud
  intro m
  exact PoV.solidez d ⟨f m.val, transporte_modelo E D f h m⟩

theorem existencia_transportada (E : PoV.Especificacion A)
    (D : PoV.Especificacion B) (f : A → B)
    (h : PreservaLeyes E D f) (e : PoV.Habitada E) : PoV.Habitada D := by
  obtain ⟨m⟩ := e
  exact ⟨⟨f m.val, transporte_modelo E D f h m⟩⟩

-- La conclusión es independiente de la implementación, no de las leyes.
theorem conclusion_abstracta (E : PoV.Especificacion A) (Q : Prop)
    (e : PoV.Habitada E) (d : PoV.Debe E (fun _ => Q)) : Q := by
  obtain ⟨m⟩ := e
  exact PoV.solidez d m

-- Una ley de precedencia abstracta basta para excluir dependencias mutuas.
-- No se necesita una representación de nodos ni una lista de aristas.
structure Precedencia (V : Type u) where
  antes : V → V → Prop
  irreflexiva : ∀ a, ¬ antes a a
  transitiva : ∀ a b c, antes a b → antes b c → antes a c

theorem precedencia_sin_ciclo_doble {V : Type u}
    (H : Precedencia V) (a b : V) :
    ¬ (H.antes a b ∧ H.antes b a) := by
  intro h
  exact H.irreflexiva a (H.transitiva a b a h.1 h.2)

-- Aplicación al contrato lógico de la propuesta: se usan los teoremas
-- ya demostrados en Light, sin especificar una implementación del analizador.
-- La existencia de un certificado acotado y la cobertura permanecen
-- como condiciones independientes, no se deducen de la identidad.
open Tres Auditoria

theorem consecuencia_del_contrato {m n : Nat}
    (F : Auditoria.Formula m n) (B : Nat)
    (s : PoV.Modelo (Light.sistema F B)) :
    Light.exito s.val → ¬ Tres.sat F :=
  PoV.solidez (Light.sin_falsos_positivos F B) s

-- Contraejemplo formal del archivo original: la axiomatización disponible
-- admite observaciones incompletas. No implica una refutación del argumento
-- original, sino que sus leyes conocidas no bastan para esa conclusión.
#print axioms independencia_de_representacion
#print axioms existencia_transportada
#print axioms conclusion_abstracta
#print axioms precedencia_sin_ciclo_doble
#print axioms consecuencia_del_contrato
#check Light.cobertura_no_derivable
#check Light.deuda_lineal
#check Light.faltantes
end LightAxiomatico
