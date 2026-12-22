use crate::syntax::SyntaxError;

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Identifiers & literals
    Ident(String),
    StringLit(String),
    IntLit(i64),
    RealLit(f64),

    // Punctuation & delimiters
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    ColonColon,
    ColonEq,
    Dot,

    // Operators
    Bang,
    AndAnd,
    OrOr,
    FatArrow,
    IffArrow,
    EqEq,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Slash,

    Eof,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub line: usize,
    pub col: usize,
}

/// Reserved keywords in `.post` syntax (must be backtick-quoted if used as raw identifiers).
pub const POST_KEYWORDS: &[&str] = &[
    "schema",
    "title",
    "description",
    "sort",
    "enum",
    "symbol",
    "def",
    "postulate",
    "fundamental",
    "auxiliary",
    "claim",
    "stance",
    "adopt",
    "step",
    "from",
    "true",
    "false",
    "if",
    "then",
    "else",
    "forall",
    "exists",
    "and",
    "or",
    "Bool",
    "Int",
    "Real",
];

pub fn tokenize(input: &str) -> Result<Vec<Token>, SyntaxError> {
    let chars: Vec<char> = input.chars().collect();
    let mut i = 0;
    let mut line = 1;
    let mut col = 1;
    let mut tokens = Vec::new();

    while i < chars.len() {
        let c = chars[i];

        // Whitespace
        if c == ' ' || c == '\t' || c == '\r' {
            i += 1;
            col += 1;
            continue;
        }
        if c == '\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }

        // Line comment: // ...
        if c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
            i += 2;
            col += 2;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
                col += 1;
            }
            continue;
        }

        let start_line = line;
        let start_col = col;

        // String literal
        if c == '"' {
            i += 1;
            col += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < chars.len() {
                let ch = chars[i];
                if ch == '"' {
                    i += 1;
                    col += 1;
                    closed = true;
                    break;
                }
                if ch == '\\' {
                    i += 1;
                    col += 1;
                    if i >= chars.len() {
                        return Err(SyntaxError::new(
                            start_line,
                            start_col,
                            "unterminated escape sequence in string literal",
                        ));
                    }
                    let esc = chars[i];
                    i += 1;
                    col += 1;
                    match esc {
                        '"' => s.push('"'),
                        '\\' => s.push('\\'),
                        'n' => s.push('\n'),
                        'r' => s.push('\r'),
                        't' => s.push('\t'),
                        other => {
                            return Err(SyntaxError::new(
                                line,
                                col,
                                format!("unsupported escape sequence '\\{other}'"),
                            ));
                        }
                    }
                } else if ch == '\n' {
                    s.push('\n');
                    i += 1;
                    line += 1;
                    col = 1;
                } else {
                    s.push(ch);
                    i += 1;
                    col += 1;
                }
            }
            if !closed {
                return Err(SyntaxError::new(
                    start_line,
                    start_col,
                    "unterminated string literal",
                ));
            }
            tokens.push(Token {
                kind: TokenKind::StringLit(s),
                line: start_line,
                col: start_col,
            });
            continue;
        }

        // Backtick-quoted identifier
        if c == '`' {
            i += 1;
            col += 1;
            let mut ident = String::new();
            let mut closed = false;
            while i < chars.len() {
                let ch = chars[i];
                if ch == '`' {
                    i += 1;
                    col += 1;
                    closed = true;
                    break;
                }
                if ch == '\n' {
                    return Err(SyntaxError::new(
                        start_line,
                        start_col,
                        "unterminated backtick identifier",
                    ));
                }
                ident.push(ch);
                i += 1;
                col += 1;
            }
            if !closed {
                return Err(SyntaxError::new(
                    start_line,
                    start_col,
                    "unterminated backtick identifier",
                ));
            }
            tokens.push(Token {
                kind: TokenKind::Ident(ident),
                line: start_line,
                col: start_col,
            });
            continue;
        }

        // Number literal (unsigned; unary `-` handled in parser so `a - 1` works unambiguously)
        if c.is_ascii_digit() {
            let mut num = String::new();
            let mut is_real = false;
            while i < chars.len() && chars[i].is_ascii_digit() {
                num.push(chars[i]);
                i += 1;
                col += 1;
            }
            if i + 1 < chars.len() && chars[i] == '.' && chars[i + 1].is_ascii_digit() {
                is_real = true;
                num.push('.');
                i += 1;
                col += 1;
                while i < chars.len() && chars[i].is_ascii_digit() {
                    num.push(chars[i]);
                    i += 1;
                    col += 1;
                }
            }
            if is_real {
                let val: f64 = num.parse().map_err(|_| {
                    SyntaxError::new(start_line, start_col, format!("invalid real literal '{num}'"))
                })?;
                tokens.push(Token {
                    kind: TokenKind::RealLit(val),
                    line: start_line,
                    col: start_col,
                });
            } else {
                let val: i64 = num.parse().map_err(|_| {
                    SyntaxError::new(
                        start_line,
                        start_col,
                        format!("invalid integer literal '{num}'"),
                    )
                })?;
                tokens.push(Token {
                    kind: TokenKind::IntLit(val),
                    line: start_line,
                    col: start_col,
                });
            }
            continue;
        }

        // Bare identifier or keyword
        if c.is_ascii_alphabetic() || c == '_' {
            let mut ident = String::new();
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                ident.push(chars[i]);
                i += 1;
                col += 1;
            }
            tokens.push(Token {
                kind: TokenKind::Ident(ident),
                line: start_line,
                col: start_col,
            });
            continue;
        }

        // Multi-char operators
        let peek1 = chars.get(i + 1).copied();
        let peek2 = chars.get(i + 2).copied();
        if c == '<' && peek1 == Some('=') && peek2 == Some('>') {
            tokens.push(Token {
                kind: TokenKind::IffArrow,
                line: start_line,
                col: start_col,
            });
            i += 3;
            col += 3;
            continue;
        }
        let two_char = match (c, peek1) {
            (':', Some(':')) => Some(TokenKind::ColonColon),
            (':', Some('=')) => Some(TokenKind::ColonEq),
            ('&', Some('&')) => Some(TokenKind::AndAnd),
            ('|', Some('|')) => Some(TokenKind::OrOr),
            ('=', Some('>')) => Some(TokenKind::FatArrow),
            ('=', Some('=')) => Some(TokenKind::EqEq),
            ('<', Some('=')) => Some(TokenKind::Le),
            ('>', Some('=')) => Some(TokenKind::Ge),
            _ => None,
        };
        if let Some(kind) = two_char {
            tokens.push(Token {
                kind,
                line: start_line,
                col: start_col,
            });
            i += 2;
            col += 2;
            continue;
        }

        // Single-char tokens
        let single = match c {
            '(' => Some(TokenKind::LParen),
            ')' => Some(TokenKind::RParen),
            '{' => Some(TokenKind::LBrace),
            '}' => Some(TokenKind::RBrace),
            '[' => Some(TokenKind::LBracket),
            ']' => Some(TokenKind::RBracket),
            ',' => Some(TokenKind::Comma),
            ':' => Some(TokenKind::Colon),
            '.' => Some(TokenKind::Dot),
            '!' => Some(TokenKind::Bang),
            '<' => Some(TokenKind::Lt),
            '>' => Some(TokenKind::Gt),
            '+' => Some(TokenKind::Plus),
            '-' => Some(TokenKind::Minus),
            '*' => Some(TokenKind::Star),
            '/' => Some(TokenKind::Slash),
            _ => None,
        };
        if let Some(kind) = single {
            tokens.push(Token {
                kind,
                line: start_line,
                col: start_col,
            });
            i += 1;
            col += 1;
            continue;
        }

        return Err(SyntaxError::new(
            start_line,
            start_col,
            format!("unexpected character '{c}'"),
        ));
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        line,
        col,
    });
    Ok(tokens)
}
