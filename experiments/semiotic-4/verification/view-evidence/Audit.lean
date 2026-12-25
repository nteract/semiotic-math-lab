import ViewEvidence
import Publication
import AxiomPolicy

run_cmd auditGuarantees [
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
