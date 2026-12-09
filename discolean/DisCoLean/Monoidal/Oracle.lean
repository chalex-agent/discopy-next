import Lean.Data.Json
import DisCoLean.Monoidal.Normalisation
import DisCoLean.Monoidal.Staircase.Oracle

/-!
`Monoidal.Diagram` as an oracle, on wires named by strings. A diagram is
written as `Diagram.encode` writes it, its layers each the list of its boxes
with their offsets, `{"dom": ["x", "y"], "layers": [[{"name": "f", "dom":
["x"], "cod": ["y"], "offset": 0}, {"name": "g", "dom": [], "cod": ["z"],
"offset": 1}]]}`, and so is the answer, with its codomain. A case names an
operation and its arguments, as for staircases, e.g. `{"op": "interchange",
"f": ..., "i": 0, "j": 1, "left": false}`. Where Python raises the answer is
`null`.
-/

namespace DisCoLean.Monoidal.Oracle
open Lean

abbrev Named := Staircase.Named

instance : DecidableEq Named.Box :=
  inferInstanceAs (DecidableEq (String × List String × List String))

abbrev Component := Layer.Component (Plumbing.ty Named)

/-- The word of `Diagram.decode_layer` of boxes on the wires `X` from
`position`, each offset past `stop`, where the box before it ends. -/
def layerWord (X : List String) :
    List (Named.Box × Nat) → Nat → Nat → Except String (List Component)
  | [], position, _ => pure (Layer.wiresOf (X.drop position))
  | (b, offset) :: rest, position, stop => do
    if offset < stop then throw s!"the box {b.1} overlaps the one before it"
    let left := (X.drop position).take (offset - stop)
    let position := position + (offset - stop)
    if (X.drop position).take b.2.1.length ≠ b.2.1 then
      throw s!"the box {b.1} is not on its domain"
    let right ← layerWord X rest (position + b.2.1.length) (offset + b.2.2.length)
    pure (Layer.wiresOf left ++ .box b :: right)

/-- `Diagram.decode_layer`, a layer passing `Layer.__init__`'s checks. -/
def decodeLayer (X : List String) (boxes : List (Named.Box × Nat)) :
    Except String (Layer (Plumbing.ty Named)) := do
  let word ← layerWord X boxes 0 0
  if h : Layer.valid word = true then pure (Layer.ofComponents word h)
  else throw "the boxes do not make a layer"

def parseBox (json : Json) : Except String (Named.Box × Nat) := do
  return ((← json.getObjValAs? String "name", ← json.getObjValAs? (List String) "dom",
    ← json.getObjValAs? (List String) "cod"), ← json.getObjValAs? Nat "offset")

/-- `Diagram.decode`, a layer at a time, checking the codomain if given. -/
def parse (json : Json) : Except String (Diagram (Plumbing.ty Named)) := do
  let dom ← json.getObjValAs? (List String) "dom"
  let layers ← (← json.getObjValAs? (List Json) "layers").mapM fun layer => do
    (← layer.getArr?).toList.mapM parseBox
  let (_, inside) ← layers.foldlM (fun (Y, ls) boxes => do
    let l ← decodeLayer Y boxes
    pure ((l.cod.inside : List String), ls ++ [l])) (dom, [])
  let some diagram := Diagram.ofLayers? (S := Named) (P := Plumbing.ty Named) (Ty.ofList dom) inside
    | throw "the layers do not compose"
  if let .ok cod := json.getObjValAs? (List String) "cod" then
    if (diagram.cod.inside : List String) ≠ cod then throw "the codomain is not the one given"
  return diagram

def encodeItem : Component × Nat → Json
  | (.box b, offset) => Json.mkObj [("name", toJson b.1), ("dom", toJson b.2.1),
    ("cod", toJson b.2.2), ("offset", toJson offset)]
  | (.plumbing X, offset) => Json.mkObj [("wires", toJson (X.inside : List String)),
    ("offset", toJson offset)]

/-- `Diagram.encode`, with the codomain. -/
def encode (f : Diagram (Plumbing.ty Named)) : Json :=
  Json.mkObj [("dom", toJson (f.dom.inside : List String)),
    ("cod", toJson (f.cod.inside : List String)),
    ("layers", Json.arr (f.inside.toArray.map fun l => Json.arr (l.boxes_and_offsets.toArray.map encodeItem)))]

def encode? : Option (Diagram (Plumbing.ty Named)) → Json
  | some f => encode f
  | none => Json.null

def answer (op : String) (case : Json) : Except String Json := do
  let f ← parse (← case.getObjVal? "f")
  let left := (case.getObjValAs? Bool "left").toOption.getD false
  match op with
  | "encode" => return encode f
  | "then" =>
    let g ← parse (← case.getObjVal? "g")
    if h : f.cod = g.dom then return encode (f.comp g h)
    throw "the diagrams do not compose"
  | "tensor" => return encode (f.tensor (← parse (← case.getObjVal? "g")))
  | "whisker_left" =>
    let X := Ty.ofList (← case.getObjValAs? (List String) "ob")
    return encode (Diagram.whiskerLeft X f).val
  | "whisker_right" =>
    let X := Ty.ofList (← case.getObjValAs? (List String) "ob")
    return encode (Diagram.whiskerRight f X).val
  | "to_staircases" => return encode f.to_staircases
  | "interchange" =>
    let i ← case.getObjValAs? Nat "i"
    let j ← case.getObjValAs? Nat "j"
    if i < f.length ∧ j < f.length then return encode? (f.interchange? i j left)
    return Json.null
  | "normalize" => return Json.arr ((f.normalize left).toArray.map encode)
  | "normal_form" =>
    return if Diagram.normalisable f then encode (Diagram.lastReduct f) else Json.null
  | "equal" =>
    let g ← parse (← case.getObjVal? "g")
    return toJson (decide (f ≈ g))
  | _ => throw s!"unknown operation {op}"

end DisCoLean.Monoidal.Oracle
