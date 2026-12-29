import ComparisonParseActions
import ComparisonParseNode
import ComparisonParseHost

namespace Feelite.ComparisonParse

theorem host_comparison : ComparisonParseSpec.HostComparison :=
  compose comparison_action end_action leaf_result comparison_node

#print axioms feelite.syntax.parser.Parser.tail_action
#print axioms feelite.syntax.parser.Parser.leaf
#print axioms feelite.syntax.parser.Parser.infix_tail
#print axioms satisfiable
#print axioms fixtures_exist
#print axioms comparison_action
#print axioms end_action
#print axioms leaf_result
#print axioms comparison_node
#print axioms depth_error
#print axioms host_comparison

end Feelite.ComparisonParse
