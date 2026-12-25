import Attribution
import Margin
import ViewEvidence
import Publication
import Disclosure
import AxiomPolicy

run_cmd auditGuarantees [
  ``Attribution.membership, ``Attribution.singleton, ``Attribution.unique,
  ``Attribution.multiple, ``Attribution.records, ``Attribution.insufficient,
  ``Margin.deltas, ``Margin.move, ``Margin.reverse,
  ``Margin.partial_totals, ``Margin.required, ``Margin.recover,
  ``Disclosure.membership, ``Disclosure.conservation, ``Disclosure.complete_iff,
  ``Disclosure.mean_independent, ``Disclosure.units, ``Disclosure.ambiguous,
  ``ViewEvidence.transfer, ``ViewEvidence.lost_iff,
  ``Publication.atomic, ``Publication.current, ``Publication.stale,
  ``Publication.reachable, ``Publication.partition, ``Publication.published_bar,
  ``ViewEvidence.enough_iff_hits,
  ``ViewEvidence.missed_iff,
  ``ViewEvidence.reusable_iff,
  ``ViewEvidence.reuse,
  ``ViewEvidence.private_iff,
  ``ViewEvidence.minimum_has_witness,
  ``ViewEvidence.more_evidence,
  ``ViewEvidence.minimum_iff]
