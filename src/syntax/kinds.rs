//! Lossless CST SyntaxKind & `rowan::Language` definition for Mneme `.mn` surface syntax.

use rowan::Language;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
#[allow(non_camel_case_types)]
pub enum SyntaxKind {
    // Trivia & errors
    WHITESPACE = 0,
    COMMENT,
    ERROR,

    // Literals & identifiers
    IDENT,
    INT,
    STRING,
    SITE_TAG, // `@site_name`

    // Keywords
    KW_ARTIFACT,
    KW_SEMANTICS,
    KW_FUEL,
    KW_EFFECT,
    KW_READ_ONLY,
    KW_EXTERNAL_WRITE,
    KW_VERSION,
    KW_DELIVERY,
    KW_NO_AUTO_RETRY,
    KW_AUTO_RETRY,
    KW_DEDUP,
    KW_NONE,
    KW_IDEMPOTENT_BY,
    KW_TRANSACTIONAL,
    KW_RECONCILE,
    KW_COMPENSATE,
    KW_RETAIN_QUERIES,
    KW_RETAIN_EVIDENCE,
    KW_RETAIN_AGGREGATE,
    KW_PURE,
    KW_FN,
    KW_WORKFLOW,
    KW_ON_LATE_EVENT,
    KW_ON_UNKNOWN_RECOVERY,
    KW_FROZEN_VOW,
    KW_SAFETY,
    KW_COMMITMENT,
    KW_AT_MOST_ONCE,
    KW_NO_UNSETTLED_AFTER_CANCEL,
    KW_REFUND_AT_MOST_ONCE,
    KW_NO_BLIND_RETRY_AFTER_EXPIRY,
    KW_CANCEL_ANY,
    KW_CANCEL_SPECIFIC,
    KW_AGGREGATE_ONLY,
    KW_STATE_MACHINE,
    KW_COUPLED_INVARIANT,
    KW_LET,
    KW_TRY,
    KW_IF,
    KW_ELSE,
    KW_MATCH,
    KW_PERFORM,
    KW_OBLIGATION,
    KW_SETTLE,
    KW_ESCALATE,
    KW_RACE,
    KW_RETURN,
    KW_TRUE,
    KW_FALSE,
    KW_UNIT,
    KW_OK,
    KW_ERR,
    KW_COMMITTED,
    KW_FAILED,
    KW_UNKNOWN,

    // Punctuation & operators
    L_BRACE,    // {
    R_BRACE,    // }
    L_PAREN,    // (
    R_PAREN,    // )
    L_BRACKET,  // [
    R_BRACKET,  // ]
    COMMA,      // ,
    COLON,      // :
    SEMI,       // ;
    DOT,        // .
    ARROW,      // ->
    FAT_ARROW,  // =>
    PIPE,       // |
    EQ,         // =
    EQ_EQ,      // ==
    BANG_EQ,    // !=
    BANG,       // !
    GT,         // >
    LT,         // <
    PLUS,       // +
    MINUS,      // -
    AMP_AMP,    // &&
    PIPE_PIPE,  // ||
    UNDERSCORE, // _

    // Composite CST nodes
    SOURCE_FILE,
    HEADER_ITEM,
    EFFECT_DECL,
    EFFECT_FIELD,
    RETAIN_DECL,
    PURE_FN_DECL,
    PARAM_LIST,
    WORKFLOW_DECL,
    HANDLER_DECL,
    VOW_DECL,
    VOW_RULE,
    BLOCK,
    LET_STMT,
    TRY_STMT,
    PERFORM_STMT,
    OBLIGATION_STMT,
    RACE_STMT,
    IF_EXPR,
    MATCH_EXPR,
    MATCH_ARM,
    PAT,
    RETURN_STMT,
    PURE_EXPR,
    BINARY_EXPR,
    UNARY_EXPR,
    CALL_EXPR,
    FIELD_EXPR,
    RECORD_EXPR,
    RECORD_FIELD,
    LIST_EXPR,
    VARIANT_EXPR,
    PAREN_EXPR,
    ARG_LIST,

    __LAST,
}

impl SyntaxKind {
    pub fn is_trivia(self) -> bool {
        matches!(self, SyntaxKind::WHITESPACE | SyntaxKind::COMMENT)
    }
}

impl From<SyntaxKind> for rowan::SyntaxKind {
    fn from(kind: SyntaxKind) -> Self {
        Self(kind as u16)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MnemeLang {}

impl Language for MnemeLang {
    type Kind = SyntaxKind;

    fn kind_from_raw(raw: rowan::SyntaxKind) -> SyntaxKind {
        assert!(raw.0 < SyntaxKind::__LAST as u16);
        match raw.0 {
            x if x == SyntaxKind::WHITESPACE as u16 => SyntaxKind::WHITESPACE,
            x if x == SyntaxKind::COMMENT as u16 => SyntaxKind::COMMENT,
            x if x == SyntaxKind::ERROR as u16 => SyntaxKind::ERROR,
            x if x == SyntaxKind::IDENT as u16 => SyntaxKind::IDENT,
            x if x == SyntaxKind::INT as u16 => SyntaxKind::INT,
            x if x == SyntaxKind::STRING as u16 => SyntaxKind::STRING,
            x if x == SyntaxKind::SITE_TAG as u16 => SyntaxKind::SITE_TAG,
            x if x == SyntaxKind::KW_ARTIFACT as u16 => SyntaxKind::KW_ARTIFACT,
            x if x == SyntaxKind::KW_SEMANTICS as u16 => SyntaxKind::KW_SEMANTICS,
            x if x == SyntaxKind::KW_FUEL as u16 => SyntaxKind::KW_FUEL,
            x if x == SyntaxKind::KW_EFFECT as u16 => SyntaxKind::KW_EFFECT,
            x if x == SyntaxKind::KW_READ_ONLY as u16 => SyntaxKind::KW_READ_ONLY,
            x if x == SyntaxKind::KW_EXTERNAL_WRITE as u16 => SyntaxKind::KW_EXTERNAL_WRITE,
            x if x == SyntaxKind::KW_VERSION as u16 => SyntaxKind::KW_VERSION,
            x if x == SyntaxKind::KW_DELIVERY as u16 => SyntaxKind::KW_DELIVERY,
            x if x == SyntaxKind::KW_NO_AUTO_RETRY as u16 => SyntaxKind::KW_NO_AUTO_RETRY,
            x if x == SyntaxKind::KW_AUTO_RETRY as u16 => SyntaxKind::KW_AUTO_RETRY,
            x if x == SyntaxKind::KW_DEDUP as u16 => SyntaxKind::KW_DEDUP,
            x if x == SyntaxKind::KW_NONE as u16 => SyntaxKind::KW_NONE,
            x if x == SyntaxKind::KW_IDEMPOTENT_BY as u16 => SyntaxKind::KW_IDEMPOTENT_BY,
            x if x == SyntaxKind::KW_TRANSACTIONAL as u16 => SyntaxKind::KW_TRANSACTIONAL,
            x if x == SyntaxKind::KW_RECONCILE as u16 => SyntaxKind::KW_RECONCILE,
            x if x == SyntaxKind::KW_COMPENSATE as u16 => SyntaxKind::KW_COMPENSATE,
            x if x == SyntaxKind::KW_RETAIN_QUERIES as u16 => SyntaxKind::KW_RETAIN_QUERIES,
            x if x == SyntaxKind::KW_RETAIN_EVIDENCE as u16 => SyntaxKind::KW_RETAIN_EVIDENCE,
            x if x == SyntaxKind::KW_RETAIN_AGGREGATE as u16 => SyntaxKind::KW_RETAIN_AGGREGATE,
            x if x == SyntaxKind::KW_PURE as u16 => SyntaxKind::KW_PURE,
            x if x == SyntaxKind::KW_FN as u16 => SyntaxKind::KW_FN,
            x if x == SyntaxKind::KW_WORKFLOW as u16 => SyntaxKind::KW_WORKFLOW,
            x if x == SyntaxKind::KW_ON_LATE_EVENT as u16 => SyntaxKind::KW_ON_LATE_EVENT,
            x if x == SyntaxKind::KW_ON_UNKNOWN_RECOVERY as u16 => SyntaxKind::KW_ON_UNKNOWN_RECOVERY,
            x if x == SyntaxKind::KW_FROZEN_VOW as u16 => SyntaxKind::KW_FROZEN_VOW,
            x if x == SyntaxKind::KW_SAFETY as u16 => SyntaxKind::KW_SAFETY,
            x if x == SyntaxKind::KW_COMMITMENT as u16 => SyntaxKind::KW_COMMITMENT,
            x if x == SyntaxKind::KW_AT_MOST_ONCE as u16 => SyntaxKind::KW_AT_MOST_ONCE,
            x if x == SyntaxKind::KW_NO_UNSETTLED_AFTER_CANCEL as u16 => SyntaxKind::KW_NO_UNSETTLED_AFTER_CANCEL,
            x if x == SyntaxKind::KW_REFUND_AT_MOST_ONCE as u16 => SyntaxKind::KW_REFUND_AT_MOST_ONCE,
            x if x == SyntaxKind::KW_NO_BLIND_RETRY_AFTER_EXPIRY as u16 => SyntaxKind::KW_NO_BLIND_RETRY_AFTER_EXPIRY,
            x if x == SyntaxKind::KW_CANCEL_ANY as u16 => SyntaxKind::KW_CANCEL_ANY,
            x if x == SyntaxKind::KW_CANCEL_SPECIFIC as u16 => SyntaxKind::KW_CANCEL_SPECIFIC,
            x if x == SyntaxKind::KW_AGGREGATE_ONLY as u16 => SyntaxKind::KW_AGGREGATE_ONLY,
            x if x == SyntaxKind::KW_STATE_MACHINE as u16 => SyntaxKind::KW_STATE_MACHINE,
            x if x == SyntaxKind::KW_COUPLED_INVARIANT as u16 => SyntaxKind::KW_COUPLED_INVARIANT,
            x if x == SyntaxKind::KW_LET as u16 => SyntaxKind::KW_LET,
            x if x == SyntaxKind::KW_TRY as u16 => SyntaxKind::KW_TRY,
            x if x == SyntaxKind::KW_IF as u16 => SyntaxKind::KW_IF,
            x if x == SyntaxKind::KW_ELSE as u16 => SyntaxKind::KW_ELSE,
            x if x == SyntaxKind::KW_MATCH as u16 => SyntaxKind::KW_MATCH,
            x if x == SyntaxKind::KW_PERFORM as u16 => SyntaxKind::KW_PERFORM,
            x if x == SyntaxKind::KW_OBLIGATION as u16 => SyntaxKind::KW_OBLIGATION,
            x if x == SyntaxKind::KW_SETTLE as u16 => SyntaxKind::KW_SETTLE,
            x if x == SyntaxKind::KW_ESCALATE as u16 => SyntaxKind::KW_ESCALATE,
            x if x == SyntaxKind::KW_RACE as u16 => SyntaxKind::KW_RACE,
            x if x == SyntaxKind::KW_RETURN as u16 => SyntaxKind::KW_RETURN,
            x if x == SyntaxKind::KW_TRUE as u16 => SyntaxKind::KW_TRUE,
            x if x == SyntaxKind::KW_FALSE as u16 => SyntaxKind::KW_FALSE,
            x if x == SyntaxKind::KW_UNIT as u16 => SyntaxKind::KW_UNIT,
            x if x == SyntaxKind::KW_OK as u16 => SyntaxKind::KW_OK,
            x if x == SyntaxKind::KW_ERR as u16 => SyntaxKind::KW_ERR,
            x if x == SyntaxKind::KW_COMMITTED as u16 => SyntaxKind::KW_COMMITTED,
            x if x == SyntaxKind::KW_FAILED as u16 => SyntaxKind::KW_FAILED,
            x if x == SyntaxKind::KW_UNKNOWN as u16 => SyntaxKind::KW_UNKNOWN,
            x if x == SyntaxKind::L_BRACE as u16 => SyntaxKind::L_BRACE,
            x if x == SyntaxKind::R_BRACE as u16 => SyntaxKind::R_BRACE,
            x if x == SyntaxKind::L_PAREN as u16 => SyntaxKind::L_PAREN,
            x if x == SyntaxKind::R_PAREN as u16 => SyntaxKind::R_PAREN,
            x if x == SyntaxKind::L_BRACKET as u16 => SyntaxKind::L_BRACKET,
            x if x == SyntaxKind::R_BRACKET as u16 => SyntaxKind::R_BRACKET,
            x if x == SyntaxKind::COMMA as u16 => SyntaxKind::COMMA,
            x if x == SyntaxKind::COLON as u16 => SyntaxKind::COLON,
            x if x == SyntaxKind::SEMI as u16 => SyntaxKind::SEMI,
            x if x == SyntaxKind::DOT as u16 => SyntaxKind::DOT,
            x if x == SyntaxKind::ARROW as u16 => SyntaxKind::ARROW,
            x if x == SyntaxKind::FAT_ARROW as u16 => SyntaxKind::FAT_ARROW,
            x if x == SyntaxKind::PIPE as u16 => SyntaxKind::PIPE,
            x if x == SyntaxKind::EQ as u16 => SyntaxKind::EQ,
            x if x == SyntaxKind::EQ_EQ as u16 => SyntaxKind::EQ_EQ,
            x if x == SyntaxKind::BANG_EQ as u16 => SyntaxKind::BANG_EQ,
            x if x == SyntaxKind::BANG as u16 => SyntaxKind::BANG,
            x if x == SyntaxKind::GT as u16 => SyntaxKind::GT,
            x if x == SyntaxKind::LT as u16 => SyntaxKind::LT,
            x if x == SyntaxKind::PLUS as u16 => SyntaxKind::PLUS,
            x if x == SyntaxKind::MINUS as u16 => SyntaxKind::MINUS,
            x if x == SyntaxKind::AMP_AMP as u16 => SyntaxKind::AMP_AMP,
            x if x == SyntaxKind::PIPE_PIPE as u16 => SyntaxKind::PIPE_PIPE,
            x if x == SyntaxKind::UNDERSCORE as u16 => SyntaxKind::UNDERSCORE,
            x if x == SyntaxKind::SOURCE_FILE as u16 => SyntaxKind::SOURCE_FILE,
            x if x == SyntaxKind::HEADER_ITEM as u16 => SyntaxKind::HEADER_ITEM,
            x if x == SyntaxKind::EFFECT_DECL as u16 => SyntaxKind::EFFECT_DECL,
            x if x == SyntaxKind::EFFECT_FIELD as u16 => SyntaxKind::EFFECT_FIELD,
            x if x == SyntaxKind::RETAIN_DECL as u16 => SyntaxKind::RETAIN_DECL,
            x if x == SyntaxKind::PURE_FN_DECL as u16 => SyntaxKind::PURE_FN_DECL,
            x if x == SyntaxKind::PARAM_LIST as u16 => SyntaxKind::PARAM_LIST,
            x if x == SyntaxKind::WORKFLOW_DECL as u16 => SyntaxKind::WORKFLOW_DECL,
            x if x == SyntaxKind::HANDLER_DECL as u16 => SyntaxKind::HANDLER_DECL,
            x if x == SyntaxKind::VOW_DECL as u16 => SyntaxKind::VOW_DECL,
            x if x == SyntaxKind::VOW_RULE as u16 => SyntaxKind::VOW_RULE,
            x if x == SyntaxKind::BLOCK as u16 => SyntaxKind::BLOCK,
            x if x == SyntaxKind::LET_STMT as u16 => SyntaxKind::LET_STMT,
            x if x == SyntaxKind::TRY_STMT as u16 => SyntaxKind::TRY_STMT,
            x if x == SyntaxKind::PERFORM_STMT as u16 => SyntaxKind::PERFORM_STMT,
            x if x == SyntaxKind::OBLIGATION_STMT as u16 => SyntaxKind::OBLIGATION_STMT,
            x if x == SyntaxKind::RACE_STMT as u16 => SyntaxKind::RACE_STMT,
            x if x == SyntaxKind::IF_EXPR as u16 => SyntaxKind::IF_EXPR,
            x if x == SyntaxKind::MATCH_EXPR as u16 => SyntaxKind::MATCH_EXPR,
            x if x == SyntaxKind::MATCH_ARM as u16 => SyntaxKind::MATCH_ARM,
            x if x == SyntaxKind::PAT as u16 => SyntaxKind::PAT,
            x if x == SyntaxKind::RETURN_STMT as u16 => SyntaxKind::RETURN_STMT,
            x if x == SyntaxKind::PURE_EXPR as u16 => SyntaxKind::PURE_EXPR,
            x if x == SyntaxKind::BINARY_EXPR as u16 => SyntaxKind::BINARY_EXPR,
            x if x == SyntaxKind::UNARY_EXPR as u16 => SyntaxKind::UNARY_EXPR,
            x if x == SyntaxKind::CALL_EXPR as u16 => SyntaxKind::CALL_EXPR,
            x if x == SyntaxKind::FIELD_EXPR as u16 => SyntaxKind::FIELD_EXPR,
            x if x == SyntaxKind::RECORD_EXPR as u16 => SyntaxKind::RECORD_EXPR,
            x if x == SyntaxKind::RECORD_FIELD as u16 => SyntaxKind::RECORD_FIELD,
            x if x == SyntaxKind::LIST_EXPR as u16 => SyntaxKind::LIST_EXPR,
            x if x == SyntaxKind::VARIANT_EXPR as u16 => SyntaxKind::VARIANT_EXPR,
            x if x == SyntaxKind::PAREN_EXPR as u16 => SyntaxKind::PAREN_EXPR,
            x if x == SyntaxKind::ARG_LIST as u16 => SyntaxKind::ARG_LIST,
            _ => SyntaxKind::ERROR,
        }
    }

    fn kind_to_raw(kind: SyntaxKind) -> rowan::SyntaxKind {
        kind.into()
    }
}

pub type SyntaxNode = rowan::SyntaxNode<MnemeLang>;
pub type SyntaxToken = rowan::SyntaxToken<MnemeLang>;
pub type SyntaxElement = rowan::SyntaxElement<MnemeLang>;
