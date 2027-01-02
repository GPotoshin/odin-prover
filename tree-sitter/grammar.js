/**
 * The clauses of 1prover, as they are in .1prover files and behind @Verif in the comments of an Odin file.
 * It follows clause_parser.odin and proof_files.odin.
 */

/// <reference types="tree-sitter-cli/dsl" />
// @ts-check

// The same order as 'operators' in syntax_tree.odin. What has no number there is between them.
const PREC = {
  CLAUSE: -1, // a clause goes on as long as it can
  CHOICE: 0, // x if c else y, forall, #Real without brackets
  IMPLIES: 10,
  OR: 20,
  AND: 30,
  COMPARE: 40,
  IN: 45,
  RANGE: 46,
  ADD: 50,
  MULTIPLY: 60,
  PREFIX: 70,
  POSTFIX: 80,
};

const CLAUSE_WORDS = [
  'requires', 'ensures', 'invariant', 'decreases', 'modifies', 'assert', 'use', 'label', 'ghost', 'witness', 'where', 'trusted',
];

const list = (rule) => seq(rule, repeat(seq(',', rule)));
const list_with_end = (rule) => optional(seq(list(rule), optional(',')));

module.exports = grammar({
  name: 'oneprover',

  word: $ => $.identifier,

  externals: $ => [
    $._if_on_next_line, // in a proof that is a step, and not 'x if c else y'
  ],

  extras: $ => [/\s/, $.comment],

  supertypes: $ => [$.expression, $.type, $.clause, $.definition],

  conflicts: $ => [
    [$.expression, $.call], // decreases n  (a && b)
    [$.expression, $.struct_literal], // switch x { case
  ],

  rules: {
    source_file: $ => seq(optional($.verif_mark), repeat($._item)),

    // What an Odin comment begins with
    verif_mark: _ => choice(seq('@Real', '@Verif'), seq('@Verif', optional('@Real'))),

    _item: $ => choice($.package_declaration, $.import_declaration, $.place, $.contract, $.definition, $.clause),

    package_declaration: $ => seq('package', field('name', $.identifier), optional(';')),
    import_declaration: $ => seq('import', optional(field('name', $.identifier)), field('path', $.string), optional(';')),

    // @(Verify=search.odin:binary_search:5#hash). What comes next are its clauses.
    place: $ => seq('@', '(', 'Verify', '=', field('path', alias(token(prec(-1, /[^)\n]+/)), $.path)), ')'),

    contract: $ => seq(
      $.verify_attribute,
      field('name', $.identifier), repeat(seq('.', field('name', $.identifier))),
      '::', 'contract', '{',
      optional($.real_mark),
      repeat(choice($.clause, $.definition, $.loop_part, $.before_part)),
      '}',
    ),
    verify_attribute: $ => seq(
      '@', '(', 'verify', '=', field('path', $.string),
      optional(seq(',', 'code', '=', field('code', $.string))),
      ')',
    ),
    real_mark: _ => '@Real',
    loop_part: $ => seq('loop', field('loop', choice($.integer, $.identifier)), $._clauses_in_braces),
    before_part: $ => seq('before', field('code', $.string), optional(field('number', $.integer)), $._clauses_in_braces),
    _clauses_in_braces: $ => seq('{', optional($.real_mark), repeat(choice($.clause, $.definition)), '}'),

    // DEFINITIONS

    definition: $ => choice(
      $.pred_definition, $.func_definition, $.lemma_definition, $.axiom_definition, $.group_definition,
      $.type_definition, $.constant_definition,
    ),

    attribute: _ => seq('@', '(', choice('opaque', 'abstract'), ')'),

    // 'label' is a clause, and 'label :: func' gives something this name.
    _new_name: $ => field('name', choice($.identifier, alias(choice(...CLAUSE_WORDS, 'proof'), $.identifier))),

    pred_definition: $ => prec.right(seq(
      optional($.attribute), $._new_name, '::', 'pred', field('parameters', $.parameters),
      optional(seq('->', field('result', $.type))), optional($.where_clause), optional(field('body', $.body)),
    )),
    func_definition: $ => prec.right(seq(
      optional($.attribute), $._new_name, '::', 'func', field('parameters', $.parameters),
      '->', field('result', $.type), optional($.where_clause), optional(field('body', $.body)),
    )),
    lemma_definition: $ => seq(
      optional($.attribute), $._new_name, '::', 'lemma', field('parameters', $.parameters),
      optional($.where_clause), field('body', $.lemma_body),
    ),
    axiom_definition: $ => seq(
      optional($.attribute), $._new_name, '::', 'axiom', field('parameters', $.parameters),
      optional($.where_clause), field('body', $.lemma_body),
    ),
    group_definition: $ => seq(
      $._new_name, '::', field('kind', choice('pred', 'func', 'lemma')),
      '{', list_with_end(field('member', $._name)), '}',
    ),

    parameters: $ => seq('(', list_with_end($.parameter), ')'),
    parameter: $ => choice(
      seq(list(field('name', $._parameter_name)), ':', field('type', $.type), optional(seq('=', field('value', $.expression)))),
      seq(field('name', $._parameter_name), ':=', field('value', $.expression)),
    ),
    _parameter_name: $ => seq(optional('$'), $.identifier),

    body: $ => prec.dynamic(1, prec(1, seq( // and not a function_literal, or a struct after 'where N > M'
      '{',
      repeat(choice($.requires_clause, $.decreases_clause, $.let, ';')),
      optional('return'), field('value', $.expression),
      '}',
    ))),
    lemma_body: $ => seq(
      '{',
      repeat(choice($.requires_clause, $.ensures_clause, $.decreases_clause, $.use_clause, $.assert_clause, $.let, $.proof, ';')),
      '}',
    ),
    let: $ => prec(PREC.CLAUSE, seq($._new_name, ':=', field('value', $.expression))),

    proof: $ => seq('proof', $.proof_block),
    proof_block: $ => seq('{', repeat(choice($.use_clause, $.assert_clause, $.let, $.proof_if, ';')), '}'),
    proof_if: $ => seq(
      choice('if', alias($._if_on_next_line, 'if')), field('condition', $.expression), field('then', $.proof_block),
      optional(seq('else', field('else', choice($.proof_block, alias($._else_if, $.proof_if))))),
    ),
    _else_if: $ => seq(
      'if', field('condition', $.expression), field('then', $.proof_block),
      optional(seq('else', field('else', choice($.proof_block, alias($._else_if, $.proof_if))))),
    ),

    type_definition: $ => seq(
      $._new_name, '::',
      field('type', choice('type', $.struct_type, $.enum_type, $.union_type, $.array_type, $.pointer_type, $.map_type)),
    ),
    constant_definition: $ => prec(PREC.CLAUSE, seq(
      $._new_name, choice('::', seq(':', field('type', $.type), ':')), field('value', $.expression),
    )),

    // CLAUSES

    clause: $ => choice(
      $.requires_clause, $.ensures_clause, $.invariant_clause, $.decreases_clause, $.modifies_clause, $.assert_clause,
      $.use_clause, $.label_clause, $.ghost_clause, $.witness_clause, $.where_clause, $.trusted_clause,
    ),

    requires_clause: $ => prec(PREC.CLAUSE, seq('requires', $.expression)),
    ensures_clause: $ => prec(PREC.CLAUSE, seq('ensures', $.expression)),
    invariant_clause: $ => prec(PREC.CLAUSE, seq('invariant', $.expression)),
    assert_clause: $ => prec(PREC.CLAUSE, seq('assert', $.expression)),
    use_clause: $ => prec(PREC.CLAUSE, seq('use', $.expression)),
    decreases_clause: $ => prec(PREC.CLAUSE, seq('decreases', list($.expression))),
    modifies_clause: $ => prec(PREC.CLAUSE, seq('modifies', list($.expression))),
    where_clause: $ => prec(PREC.CLAUSE, seq('where', list(choice($.expression, $.type_comparison)))),
    type_comparison: $ => prec(1, seq(
      field('left', $.expression), field('operator', choice('==', '!=')),
      field('right', choice($.procedure_type, $.pointer_type, $.array_type, $.map_type)),
    )),
    label_clause: $ => seq('label', field('name', $.identifier)),
    trusted_clause: _ => 'trusted',
    witness_clause: $ => seq('witness', $._ghosts),
    ghost_clause: $ => prec(PREC.CLAUSE, seq('ghost', choice(
      $._ghosts,
      seq(field('name', $.identifier), ':', field('type', $.type), '=', field('value', $.expression)),
      seq(list(field('name', $.identifier)), ':=', list(field('value', $.expression))),
      seq(field('name', $.identifier), field('operator', choice('=', '+=', '-=', '*=')), field('value', $.expression)),
    ))),
    _ghosts: $ => seq(list(field('name', $.identifier)), ':', field('type', $.type)),

    // EXPRESSIONS

    expression: $ => choice(
      $.identifier, alias($._keyword_as_name, $.identifier), $.integer, $.float, $.string, $.rune, $.boolean, $.nil, $.enum_value,
      $.parenthesized, $.literal, $.struct_literal, $.function_literal,
      $.unary_expression, $.transmute_expression, $.binary_expression, $.in_expression,
      $.conditional_expression, $.ternary_expression, $.quantifier, $.switch_expression, $.real_expression,
      $.call, $.field_expression, $.index_expression, $.slice_expression, $.update_expression, $.variant_expression, $.dereference,
    ),

    _keyword_as_name: _ => prec(-1, choice('pred', 'func')), // what has no bracket behind it

    parenthesized: $ => seq('(', $.expression, ')'),

    conditional_expression: $ => prec.right(PREC.CHOICE, seq(
      field('then', $.expression), 'if', field('condition', $.expression), 'else', field('else', $.expression),
    )),
    ternary_expression: $ => prec.right(PREC.CHOICE, seq(
      field('condition', $.expression), '?', field('then', $.expression), ':', field('else', $.expression),
    )),

    quantifier: $ => prec.right(PREC.CHOICE, seq(
      field('kind', choice('forall', 'exists')),
      choice($._binding_names, list($.binding)),
      '::', field('body', $.expression),
    )),
    _binding_names: $ => list(field('name', $.identifier)),
    binding: $ => seq(
      $._binding_names,
      choice(seq('in', field('domain', choice($.range, $.expression))), seq(':', field('type', $.type))),
    ),
    range: $ => prec(PREC.RANGE, seq(field('low', $.expression), field('operator', choice('..<', '..=')), field('high', $.expression))),

    switch_expression: $ => seq('switch', field('subject', $.expression), '{', repeat($.case), '}'),
    case: $ => seq(
      'case', optional(list(field('label', choice($.expression, $.pointer_type, $.array_type, $.map_type)))), ':',
      field('value', $.expression),
    ),

    // '#Real(x < y) && z' is only about what is in the brackets, and '#Real x < y' about all of it.
    real_expression: $ => choice(
      prec(PREC.POSTFIX + 1, seq('#Real', '(', $.expression, ')')),
      prec.right(PREC.CHOICE, seq('#Real', $.expression)),
    ),

    unary_expression: $ => prec.right(PREC.PREFIX, seq(field('operator', choice('-', '!', '~', '&')), $.expression)),
    transmute_expression: $ => prec.right(PREC.PREFIX, seq('transmute', '(', field('type', $.type), ')', $.expression)),

    binary_expression: $ => {
      const of = (precedence, join, operator) => join(precedence, seq(
        field('left', $.expression), field('operator', operator), field('right', $.expression),
      ));
      return choice(
        of(PREC.IMPLIES, prec.right, '==>'),
        of(PREC.OR, prec.left, '||'),
        of(PREC.AND, prec.left, '&&'),
        of(PREC.COMPARE, prec.left, choice('==', '!=', '>=', '>', '<=', '<')),
        of(PREC.ADD, prec.left, choice('+', '-', '|', '~')),
        of(PREC.MULTIPLY, prec.left, choice('*', '/', '%', '%%', '&', '&~', '<<', '>>')),
      );
    },
    in_expression: $ => prec.left(PREC.IN, seq(
      field('left', $.expression), field('operator', choice('in', 'not_in')), field('right', choice($.range, $.expression)),
    )),

    // Without a precedence, because only what follows says if this is one: 'decreases n  (a && b)' and 'switch x { case' have none.
    call: $ => seq(
      field('function', choice($.identifier, $.field_expression, $.index_expression)),
      '(', list_with_end(field('argument', $.expression)), ')',
    ),
    field_expression: $ => prec(PREC.POSTFIX, seq(field('value', $.expression), '.', field('field', $.identifier))),
    index_expression: $ => prec(PREC.POSTFIX, seq(field('value', $.expression), '[', list(field('index', $.expression)), ']')),
    slice_expression: $ => prec(PREC.POSTFIX, seq(
      field('value', $.expression), '[', optional(field('low', $.expression)), ':', optional(field('high', $.expression)), ']',
    )),
    update_expression: $ => prec(PREC.POSTFIX, seq(
      field('value', $.expression), '[', field('index', $.expression), ':=', field('new', $.expression), ']',
    )),
    variant_expression: $ => prec(PREC.POSTFIX, seq(field('value', $.expression), '.', '(', field('type', $.type), ')')),
    dereference: $ => prec(PREC.POSTFIX, seq($.expression, '^')),

    enum_value: $ => seq('.', $.identifier),

    literal: $ => seq(optional(field('type', $.array_type)), '{', list_with_end(choice($.element, $.rest, $.expression)), '}'),
    struct_literal: $ => seq(
      field('type', choice($.identifier, $.field_expression, $.call)), '{', list_with_end(choice($.element, $.expression)), '}',
    ),
    element: $ => seq(field('key', $.expression), '=', field('value', $.expression)),
    rest: $ => seq('..', $.expression),

    // func(n: Nat) -> Real { 1 / (n + 1) } or pred(x: int) { x > y } where a procedure is wanted
    function_literal: $ => seq(
      choice(
        seq('func', field('parameters', $.parameters), '->', field('result', $.type)),
        seq('pred', field('parameters', $.parameters)),
      ),
      '{', optional('return'), field('value', $.expression), '}',
    ),

    // TYPES

    type: $ => choice($.type_name, $.generic_type, $.polymorphic_type, $.array_type, $.pointer_type, $.map_type, $.procedure_type),

    _name: $ => choice($.identifier, $.qualified_name),
    qualified_name: $ => prec(1, seq(field('package', $.identifier), '.', field('name', $.identifier))),

    type_name: $ => $._name,
    generic_type: $ => prec(1, seq(field('name', $._name), '(', list(field('argument', choice($.type, $.integer))), ')')),
    polymorphic_type: $ => prec.right(seq('$', field('name', $.identifier), optional(seq('/', field('specialization', $.type))))),
    array_type: $ => seq(
      '[', optional(field('length', choice('?', 'dynamic', seq('$', $.identifier), $.expression))), ']', field('element', $.type),
    ),
    pointer_type: $ => seq('^', field('to', $.type)),
    map_type: $ => seq('map', '[', field('key', $.type), ']', field('value', $.type)),
    procedure_type: $ => prec.right(seq('proc', field('parameters', $.parameters), optional(seq('->', field('result', $.type))))),

    struct_type: $ => seq(
      'struct', optional(field('parameters', $.parameters)), repeat($.directive), '{', list_with_end($.field), '}',
    ),
    field: $ => seq(
      optional('using'), list(field('name', $.identifier)), ':', field('type', $.type), optional(field('tag', $.string)),
    ),
    union_type: $ => seq(
      'union', optional(field('parameters', $.parameters)), repeat($.directive), '{', list_with_end(field('variant', $.type)), '}',
    ),
    enum_type: $ => seq(
      'enum', optional(field('type', $.type)), '{',
      list_with_end(seq(field('name', $.identifier), optional(seq('=', field('value', $.expression))))), '}',
    ),
    directive: _ => /#[a-z_]+/,

    // TOKENS

    boolean: _ => choice('true', 'false'),
    nil: _ => 'nil',
    identifier: _ => /[_\p{L}][_\p{L}\p{N}]*/u,
    integer: _ => token(choice(/[0-9][0-9_]*/, /0[xh][0-9a-fA-F_]+/, /0b[01_]+/, /0o[0-7_]+/)),
    float: _ => token(choice(
      /[0-9][0-9_]*\.[0-9][0-9_]*([eE][+-]?[0-9][0-9_]*)?i?/,
      /[0-9][0-9_]*[eE][+-]?[0-9][0-9_]*i?/,
      /[0-9][0-9_]*i/,
    )),
    string: _ => token(choice(/"([^"\\\n]|\\.)*"/, /`[^`]*`/)),
    rune: _ => token(/'([^'\\\n]|\\[^\n])+'/),
    comment: _ => token(choice(/\/\/[^\n]*/, /\/\*[^*]*\*+([^/*][^*]*\*+)*\//)),
  },
});
