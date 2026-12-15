import ViewEvidence
import AxiomPolicy

run_cmd auditGuarantees [
  ``ViewEvidence.enough_iff_hits,
  ``ViewEvidence.missed_iff,
  ``ViewEvidence.reusable_iff,
  ``ViewEvidence.reuse,
  ``ViewEvidence.private_iff,
  ``ViewEvidence.minimum_has_witness,
  ``ViewEvidence.more_evidence,
  ``ViewEvidence.minimum_iff]
