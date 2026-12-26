"""作为 Lean 统一入口的扩展，由新生成的版本 3 正文建立数学对象及证明回执。
直接运行时从 stdin 读取版本 3，向 stdout 只写 global 字段的值。
"""
from collections import Counter,defaultdict
import json
import sys

from global_math import BOOKS, CONFIGS, CONFIG_TITLES, VARIABLES, SENSES, compile_rows, freeze
from global_ledger import incidence,source_index,question_ledger,require
from global_choices import reading_catalog
from global_open import variables, finite_product, bind_unknowns
from global_fragments import interpret
from global_history import chapter_counts
from global_modal import registry
from global_shared import five_paths,common_uses,cross_topics
from global_bridges import schema, case_trials
from global_closure import corpus_inputs,explain,accepted
from global_accounting import accounts,incremental,bind_pending,apply_models
from global_parameters import comparison
from global_program import build
from global_conflicts import certificate,propagate
from global_evidence import sources,LITERATURE
from global_decisions import resolutions
from global_terms import symbols
from global_contrasts import original_pairs
from global_instantiation import instantiate
from global_material_links import compile_materials
from global_books import sw_calendar,volumes,courses,wb_sweat
from global_books import sw_scope,ls_scope,sh_scope,wb_scope,bc_scope
from global_books import jg_reports
from global_books import sw_pulse,ls_pulse,sh_pulse,wb_pulse,bc_regions
import global_temporal_domains
import global_solver_modalities
import global_regions
import global_robustness
import global_region_relations
import global_classification_laws
import global_solver_cases
import global_solver_projection
from global_solver_storage import pack_all, verify_roundtrip
import global_action_domains
from global_class_keys import ROLE_MODULES
import global_observations
from global_books import sw_episodes,nj_episodes,sh_stages,jg_focus,wb_episodes,bc_episodes
import global_state_space
import global_stage_trials
import global_solver_derivations
import global_exclusions
import global_sweat_terms
import global_arguments
import global_quantifiers
import global_frames
import global_people
import global_solver_patient
import global_solver_comparison
import global_named
import global_solver_labels
import global_solver_families
import global_family_check
import global_clinical
import global_senses
import global_patient_methods
import global_sense_trials
import global_disputes
import global_solver_archive as archive
import global_registry
import global_referents
from global_document import chunks
from global_books import sw_causes,ls_causes,sh_causes,jg_causes,wb_causes
from global_books import sw_limits,ls_limits,wb_limits,sh_limits,bc_limits
from global_books import sw_classes,ls_classes,wb_classes,sh_classes,nj_classes,jg_classes,wb_stages,bc_states
import global_routes
import global_open_models
import global_dependencies
import global_solver_trials
import global_objects
import global_readings
import global_witness
import global_solver_provenance as provenance
import global_solver_options as options


def encode(x):
    return json.dumps(x,ensure_ascii=False,separators=(",",":"),allow_nan=False)


def domain_index(forms):
    domains=defaultdict(set)
    for f in forms:
        domains[f["predicate"]].add((f["subject"][0],f["object"][0]))
    return {p:[list(k) for k in sorted(v)] for p,v in sorted(domains.items())}


def restricted(program,inputs,named):
    rows={}
    for code in BOOKS:
        test=explain(program,"adopted",inputs,named,{code})
        # 令所有选择与主表一致，分书模型只看本书及公共逻辑；实际读回时从头重算。
        rows[code]={k:test[k] for k in ("active","unreachable","branches","reachable","checked")}
        rows[code]["inconsistent_inputs"]=[x["input"] for x in test["bad"]]
    return rows


def decision_positions(items,links):
    ans=defaultdict(list)
    for link in links:
        for k in link["sources"]:
            require(k in items,k)
            ans[k].append(link["id"])
    return dict(ans)


def assemble(doc):
    require(doc["schema_version"]==3,"版本 3 入口")
    research=doc["research"]
    studies={x["id"]:x for g in research["studies"] for x in g["findings"]}
    baseline=incidence(research)
    evidence=source_index()
    questions=question_ledger(research,evidence)
    books={k:book.check(research) for k,book in BOOKS.items()}
    forms,citations,items,recipes=compile_rows(research)
    read=schema(forms,citations)
    bind_pending(research,forms,citations,items)
    pending=variables(research,citations,items)
    history=chapter_counts(research)
    fragments=interpret(items)
    unknowns=bind_unknowns(pending,items,citations,history,fragments)
    open_models=global_open_models.build(research,pending,unknowns,history,fragments)
    apply_models(citations,open_models,evidence)
    subtests=case_trials(read,books)
    comparisons=comparison(read,studies)
    materials=compile_materials(research)
    table,overrides,links=build(forms,citations,items,materials)
    program=table.export()
    inputs,named=corpus_inputs(program)
    program.update(inputs=inputs,named=named)
    profiles={k:explain(program,k,inputs,named) for k in CONFIGS}
    ledger=accounts(research,citations,program,profiles)
    progress=incremental(program,links,ledger["batches"],profiles["joint"])
    local=restricted(program,inputs,named)
    # 原读、采用和有据联合分别重建。不同读法即使产生相同的冲突清单，也不代替重新检验。
    groups={"sw":sw_classes,"ls":ls_classes,"wb":wb_classes,"sh":sh_classes,"nj":nj_classes,"jg":jg_classes,
            "wb_stages":wb_stages,"bc":bc_states}
    classifications={k:m.generate(research,read,overrides) for k,m in groups.items()}
    limits={m.__name__.split(".")[-1]:m.generate(research,read,overrides)
            for m in (sw_limits,ls_limits,sh_limits,wb_limits,bc_limits)}
    conflicts,grouped={},{}
    for k,x in profiles.items():
        support=propagate(program,x["active"])
        conflicts[k]=certificate(program,x["active"],support,lazy=True)
        grouped[k]=provenance.build(program,k,citations,conflicts[k],support)
        del support
    selections={k:options.build(program,k,assignment) for k,assignment in profiles.items()}
    result=dict(version=1,configurations=dict(zip(CONFIGS,CONFIG_TITLES)),
        classifications=classifications,limits=limits,
        scopes={m.__name__.split(".")[-1]:m.generate(research,read,overrides)
                for m in (sw_scope,ls_scope,sh_scope,wb_scope,bc_scope)},
        region_sources={m.__name__.split(".")[-1]:m.generate(research,read,overrides)
                for m in (sw_pulse,ls_pulse,sh_pulse,wb_pulse,bc_regions)},
        objects=global_objects.build(forms,citations,overrides,program,profiles,recipes,items),
        reading_map=global_readings.build(research,read,overrides,citations),
        dependencies=global_dependencies.extract(evidence),
        hypotheses=global_solver_trials.build(research,forms,citations,overrides,program,profiles),
        materials=materials,calendar=sw_calendar.generate(research,read,overrides),
        volumes=volumes.generate(research,read,overrides),
        courses=courses.generate(research,read,overrides),
        wind=wb_sweat.generate(research,read,overrides),open_models=open_models,
        provenance=grouped,option_models=selections,
        instantiation=instantiate(forms,citations,items,program,profiles,overrides),
        source_overlap=baseline,signatures=evidence,questions=questions,
        readings=reading_catalog(research),open_readings=pending,open_combinations=finite_product(pending),
        citations=citations,formulae=forms,parameters=overrides,domain_signatures=domain_index(forms),
        modal_scope=registry(items,read),unknowns=unknowns,history=history,fragments=fragments,
        frames=VARIABLES,concepts=SENSES,term_structure=symbols(program),recipes=recipes,books=books,
        correspondences=links,correspondence_index=decision_positions(items,links),
        common_uses=common_uses(program,items),taste=five_paths(read),
        cross_topics=cross_topics(baseline,questions,program,citations,links),
        experiments=subtests,comparisons=comparisons,programme_version=1,
        program=program,profiles=profiles,conflicts=conflicts,
        opposite=original_pairs(research,program,citations,read),
        local=local,ledger=ledger,progress=progress,additional_sources=sources(),abstracts=LITERATURE,
        decisions=resolutions(program,profiles,conflicts,links,research))
    result["temporal_domains"]=global_temporal_domains.build(result)
    result["premises"]=global_routes.components(result)
    result["clinical"]=global_clinical.build(result,research)
    result["joint_witness"]=global_witness.build(result)
    result["modal_trials"]=global_solver_modalities.build(result)
    result["regions"]=global_regions.build(result)
    result["relation_shapes"]=global_region_relations.build(result)
    result["robustness"]=global_robustness.build(result)
    result["classification_laws"]=global_classification_laws.build(result,research)
    result["agreement"]=global_solver_cases.build(result)
    result["conflict_projection"]=global_solver_projection.build(result)
    result["patient_projection"]=global_solver_patient.build(result)
    result["profile_comparison"]=global_solver_comparison.build(result)
    result["action_domains"]=global_action_domains.build(result,research)
    result["roles"]={m.__name__.split(".")[-1]:m.generate(research,read,overrides) for m in ROLE_MODULES}
    result["observations"]={m.__name__.split(".")[-1]:m.generate(research,read,overrides)
                            for m in global_observations.MODULES}
    result["episodes"]={m.__name__.split(".")[-1]:m.generate(research,read,overrides)
                        for m in (sw_episodes,nj_episodes,sh_stages,jg_focus,wb_episodes,bc_episodes)}
    result["sweat_terms"]=global_sweat_terms.generate(research,read,overrides)
    result["source_spans"]=global_arguments.index(result)
    result["applications"]={m.__name__.split(".")[-1]:m.generate(research,read,overrides)
                            for m in global_arguments.MODULES}
    result["quantifiers"]=global_quantifiers.build(result,research)
    result["reported_case"]=jg_reports.build(result,research)
    result["frame_review"]=global_frames.generate(research,read,overrides)
    result["patient_sources"]={m.__name__.split(".")[-1]:m.generate(research,read,overrides)
                               for m in global_people.BOOKS}
    result["senses"]={m.__name__.split(".")[-1]:m.generate(research,read,overrides)
                       for m in global_senses.MODULES}
    result["sense_scope"]=global_senses.audit(result)
    result["sense_trials"]=global_sense_trials.build(result)
    result["patient_methods"]=global_patient_methods.build(result)
    result["state_space"]=global_state_space.build(result)
    result["stage_trials"]=global_stage_trials.build(result)
    result["derivations"]=global_solver_derivations.build(result)
    result["exclusions"]=global_exclusions.build(result,research)
    result["causes"]={m.__name__.split(".")[-1]:m.generate(research,read,overrides)
                     for m in (sw_causes,ls_causes,sh_causes,jg_causes,wb_causes)}
    result["disputes"]=global_disputes.build(result)
    result["registry"]=global_registry.build(result,research)
    result["referents"]=global_referents.build(result)
    result["naming"]=global_named.build(result,research)
    result["label_boundaries"]=global_solver_labels.build(result,global_named.program(result))
    result["families"]=global_solver_families.build(result,global_named.program(result))
    global_family_check.add_ledger(result,global_named.program(result))
    stored=pack_all(result["conflicts"])
    verify_roundtrip(result["conflicts"],stored)
    saved=dict(result,conflicts=stored)
    packed=archive.pack_global(saved)
    archive.verify_global_roundtrip(saved,packed)
    return packed


if __name__=="__main__":
    sys.stdout.writelines(chunks(assemble(json.load(sys.stdin))))
