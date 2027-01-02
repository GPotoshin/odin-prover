#include "tree_sitter/parser.h"

// Only one thing can't be said in grammar.js: in a proof, an 'if' on a new line is a step, and on the same line it is 'x if c else y'.

enum { IF_ON_NEXT_LINE };

void *tree_sitter_oneprover_external_scanner_create(void) { return 0; }
void tree_sitter_oneprover_external_scanner_destroy(void *state) {}
unsigned tree_sitter_oneprover_external_scanner_serialize(void *state, char *buffer) { return 0; }
void tree_sitter_oneprover_external_scanner_deserialize(void *state, const char *buffer, unsigned length) {}

static bool is_part_of_name(int32_t c) {
  return c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c >= 0x80;
}

bool tree_sitter_oneprover_external_scanner_scan(void *state, TSLexer *lexer, const bool *is_valid) {
  if (!is_valid[IF_ON_NEXT_LINE]) return false;
  bool is_next_line = false;
  while (lexer->lookahead == ' ' || lexer->lookahead == '\t' || lexer->lookahead == '\r' || lexer->lookahead == '\n') {
    is_next_line |= lexer->lookahead == '\n';
    lexer->advance(lexer, true);
  }
  if (!is_next_line || lexer->lookahead != 'i') return false;
  lexer->advance(lexer, false);
  if (lexer->lookahead != 'f') return false;
  lexer->advance(lexer, false);
  lexer->result_symbol = IF_ON_NEXT_LINE;
  return !is_part_of_name(lexer->lookahead);
}
