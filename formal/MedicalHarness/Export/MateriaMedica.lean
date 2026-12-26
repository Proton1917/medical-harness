import MedicalHarness.Sources
import MedicalHarness.Export.Json
import MedicalHarness.Display

namespace MedicalHarness.Export
open Sources Json

def source (c : Citation) : Json :=
  obj [("id", str c.id), ("book", str c.book.title), ("chapter", str c.chapter),
    ("display_book",str (Display.simplified c.book.title)),
    ("display_chapter",str (Display.simplified c.chapter)),
    ("clause", optional str c.clause), ("file", str c.book.file),
    ("line_start", num c.first), ("line_end", num c.last)]

namespace MateriaMedica
open MedicalHarness.MateriaMedica

private def reviewCode : Review → String
  | .regular => "regular"
  | .differentName => "different_name"
  | .multipleMentions => "multiple_mentions"

/-- false 专指“無毒”。未明记时不把“没有肯定记载”误写成“明确否定”。 -/
private def toxicity (m : Mark) : Json :=
  obj [("wording", if m.assertion.isSome then str m.wording else null),
    ("asserted", optional flag m.assertion), ("degree", optional str m.degree)]

private def drug (d : DrugText) : Json :=
  let e := d.entry
  obj [("number", num e.number), ("title", str e.title), ("body_name", str d.bodyName),
    ("display_name",str (Display.herbLabel e.number d.bodyName)),
    ("heading", str d.heading), ("body", str d.body), ("evidence", str e.evidence),
    ("toxicity", toxicity e.mark), ("review", str (reviewCode e.review)),
    ("source", source (drugCitation e))]

private def interval (r : Reading) : Json :=
  let lo := lower r
  let hi := upper r
  obj [("lower", num lo), ("upper", num hi),
    ("unresolved", array ((listedNumbers (unresolved r)).map num)),
    ("majority_for_every_completion", flag (decide (entries.length < 2 * lo)))]

def data (ds : List DrugText) : Json :=
  let thresholdCount := entries.length / 2 + 1
  obj [("sources", strings ["bcPreface"]),
    ("assumptions", array [
      assumption "by_entry" ["bcPreface"] "一号一条，按主条计，有大毒和有小毒均为肯定",
      assumption "set_aside" ["bcPreface"] "另将需辨析的主条暂列待定",
      assumption "strict_majority" ["bcPreface"] "肯定数严格超过全部编号的一半",
      assumption "degree" ["bcPreface"] "以明记有大毒为高程度标准"]),
    ("counts", obj [("total", num entries.length), ("affirmative", num recorded),
      ("toxic_unspecified_degree", num (countMark .toxic)), ("high", num (countMark .high)),
      ("slight", num (countMark .slight)), ("negative", num (countMark .nonToxic)),
      ("unrecorded", num (countMark .unrecorded))]),
    ("all_recorded_toxic", flag (entries.all (fun e => e.mark.affirmative))),
    ("counterexample", num dahuang.number),
    ("majority_threshold", num thresholdCount),
    ("by_entry", interval .byEntry), ("set_aside", interval .setAside),
    ("high_degree_majority", flag (decide (thresholdCount ≤ countMark .high))),
    ("proofs", proofs [``catalogue_order, ``wording_counts, ``unrecorded_entries,
      ``review_entries, ``dahuang_record, ``not_all_recorded, ``dahuang_refutes_every_completion,
      ``bounds, ``exact_endpoints, ``recorded_majority, ``majority_stable, ``degree_threshold,
      ``exported_fields_iff]),
    ("entries", rows (ds.map drug))]

end MateriaMedica
end MedicalHarness.Export
