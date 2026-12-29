import Init

/-!
# Proof of Vagueness · cálculo de totalidades

Una derivación de Debe conserva todas las alternativas. Una derivación
de Puede justifica una posibilidad, sin convertirla en una necesidad.
Las reglas son inductivas. La denotación mundos se define por separado.
Los predicados y las relaciones pueden ser arbitrarios, incluso infinitos.
Las premisas locales se demuestran en Lean y no se presuponen decidibles.

Núcleo del tautologismo utilizado en este archivo autónomo.
-/
namespace Tautologismo
universe u v
abbrev Total (A : Type u) := A → Prop
def todo {A : Type u} : Total A := fun _ => True
def imagen {A : Type u} {B : Type v} (R : A → B → Prop) (X : Total A) : Total B :=
  fun b => ∃ a, X a ∧ R a b
abbrev Valor := Total Bool
def signos (p q : Prop) : Valor
  | true => p
  | false => q
def clasica (P : Prop) := signos P (¬ P)
def observar {A : Type u} (X P : Total A) : Valor :=
  imagen (fun a b => clasica (P a) b) X
end Tautologismo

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
