use std::collections::HashSet;

use crate::ir::{
    CURRENT_SCHEMA_VERSION, Claim, Definition, DerivationStep, Document, EnumDecl, Expr,
    Postulate, PostulateKind, Sort, SortDecl, Stance, SymbolDecl, TypedParam,
};
use crate::syntax::SyntaxError;
use crate::syntax::lexer::{Token, TokenKind, tokenize};

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("tokens always end with Eof"))
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.peek().kind
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn err_here(&self, msg: impl Into<String>) -> SyntaxError {
        let t = self.peek();
        SyntaxError::new(t.line, t.col, msg)
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(s) if s == kw)
    }

    fn expect_kw(&mut self, kw: &str) -> Result<(), SyntaxError> {
        if self.is_kw(kw) {
            self.bump();
            Ok(())
        } else {
            Err(self.err_here(format!("expected keyword '{kw}', found {:?}", self.peek_kind())))
        }
    }

    fn expect_token(&mut self, expected: TokenKind) -> Result<(), SyntaxError> {
        if *self.peek_kind() == expected {
            self.bump();
            Ok(())
        } else {
            Err(self.err_here(format!(
                "expected {:?}, found {:?}",
                expected,
                self.peek_kind()
            )))
        }
    }

    fn expect_ident(&mut self) -> Result<String, SyntaxError> {
        match self.bump() {
            Token {
                kind: TokenKind::Ident(s),
                ..
            } => Ok(s),
            other => Err(SyntaxError::new(
                other.line,
                other.col,
                format!("expected identifier, found {:?}", other.kind),
            )),
        }
    }

    fn expect_string(&mut self) -> Result<String, SyntaxError> {
        match self.bump() {
            Token {
                kind: TokenKind::StringLit(s),
                ..
            } => Ok(s),
            other => Err(SyntaxError::new(
                other.line,
                other.col,
                format!("expected string literal, found {:?}", other.kind),
            )),
        }
    }

    fn parse_document(&mut self) -> Result<Document, SyntaxError> {
        let mut schema_version: Option<String> = None;
        let mut title: Option<String> = None;
        let mut description: Option<String> = None;
        let mut sorts = Vec::new();
        let mut enums = Vec::new();
        let mut symbols = Vec::new();
        let mut definitions = Vec::new();
        let mut postulates = Vec::new();
        let mut claims = Vec::new();
        let mut stances = Vec::new();

        while *self.peek_kind() != TokenKind::Eof {
            let kw = match self.peek_kind() {
                TokenKind::Ident(s) => s.clone(),
                other => {
                    return Err(self.err_here(format!(
                        "expected top-level declaration, found {other:?}"
                    )));
                }
            };

            match kw.as_str() {
                "schema" => {
                    self.bump();
                    schema_version = Some(self.expect_string()?);
                }
                "title" => {
                    self.bump();
                    title = Some(self.expect_string()?);
                }
                "description" => {
                    self.bump();
                    description = Some(self.expect_string()?);
                }
                "sort" => {
                    self.bump();
                    let name = self.expect_ident()?;
                    let desc = self.expect_string()?;
                    sorts.push(SortDecl {
                        name,
                        description: desc,
                    });
                }
                "enum" => {
                    self.bump();
                    let name = self.expect_ident()?;
                    self.expect_token(TokenKind::LBrace)?;
                    let mut variants = Vec::new();
                    if *self.peek_kind() != TokenKind::RBrace {
                        loop {
                            variants.push(self.expect_ident()?);
                            if *self.peek_kind() == TokenKind::Comma {
                                self.bump();
                                if *self.peek_kind() == TokenKind::RBrace {
                                    break;
                                }
                            } else {
                                break;
                            }
                        }
                    }
                    self.expect_token(TokenKind::RBrace)?;
                    let desc = self.expect_string()?;
                    enums.push(EnumDecl {
                        name,
                        variants,
                        description: desc,
                    });
                }
                "symbol" => {
                    self.bump();
                    let name = self.expect_ident()?;
                    let mut params = Vec::new();
                    if *self.peek_kind() == TokenKind::LParen {
                        self.bump();
                        if *self.peek_kind() != TokenKind::RParen {
                            loop {
                                params.push(self.parse_sort()?);
                                if *self.peek_kind() == TokenKind::Comma {
                                    self.bump();
                                } else {
                                    break;
                                }
                            }
                        }
                        self.expect_token(TokenKind::RParen)?;
                    }
                    self.expect_token(TokenKind::Colon)?;
                    let return_sort = self.parse_sort()?;
                    let desc = self.expect_string()?;
                    symbols.push(SymbolDecl {
                        name,
                        params,
                        return_sort,
                        description: desc,
                    });
                }
                "def" => {
                    self.bump();
                    let name = self.expect_ident()?;
                    let mut params = Vec::new();
                    if *self.peek_kind() == TokenKind::LParen {
                        self.bump();
                        if *self.peek_kind() != TokenKind::RParen {
                            params = self.parse_typed_params()?;
                        }
                        self.expect_token(TokenKind::RParen)?;
                    }
                    self.expect_token(TokenKind::Colon)?;
                    let return_sort = self.parse_sort()?;
                    self.expect_token(TokenKind::ColonEq)?;
                    let mut bound = HashSet::new();
                    for p in &params {
                        bound.insert(p.name.clone());
                    }
                    let body = self.parse_expr(&bound)?;
                    let natural_text = self.expect_string()?;
                    definitions.push(Definition {
                        name,
                        params,
                        return_sort,
                        body,
                        natural_text,
                    });
                }
                "postulate" => {
                    self.bump();
                    let kind = if self.is_kw("fundamental") {
                        self.bump();
                        PostulateKind::Fundamental
                    } else if self.is_kw("auxiliary") {
                        self.bump();
                        self.expect_token(TokenKind::LParen)?;
                        let condition_note = self.expect_string()?;
                        self.expect_token(TokenKind::RParen)?;
                        PostulateKind::Auxiliary { condition_note }
                    } else {
                        return Err(self.err_here(
                            "expected 'fundamental' or 'auxiliary(...)' after 'postulate'",
                        ));
                    };
                    let id = self.expect_ident()?;
                    self.expect_token(TokenKind::ColonEq)?;
                    let empty_bound = HashSet::new();
                    let formula = self.parse_expr(&empty_bound)?;
                    let natural_text = self.expect_string()?;
                    postulates.push(Postulate {
                        id,
                        kind,
                        formula,
                        natural_text,
                    });
                }
                "claim" => {
                    self.bump();
                    let id = self.expect_ident()?;
                    self.expect_token(TokenKind::ColonEq)?;
                    let empty_bound = HashSet::new();
                    let formula = self.parse_expr(&empty_bound)?;
                    let natural_text = self.expect_string()?;
                    claims.push(Claim {
                        id,
                        formula,
                        natural_text,
                    });
                }
                "stance" => {
                    self.bump();
                    let id = self.expect_ident()?;
                    let name = self.expect_string()?;
                    self.expect_token(TokenKind::LBrace)?;
                    let mut adopted_postulates = Vec::new();
                    let mut stance_claims = Vec::new();
                    let mut derivation = Vec::new();
                    let empty_bound = HashSet::new();

                    while *self.peek_kind() != TokenKind::RBrace
                        && *self.peek_kind() != TokenKind::Eof
                    {
                        if self.is_kw("adopt") {
                            self.bump();
                            adopted_postulates.extend(self.parse_ident_list()?);
                        } else if self.is_kw("claim") {
                            self.bump();
                            stance_claims.extend(self.parse_ident_list()?);
                        } else if self.is_kw("step") {
                            self.bump();
                            let step_id = self.expect_ident()?;
                            self.expect_kw("from")?;
                            self.expect_token(TokenKind::LBracket)?;
                            let mut premises = Vec::new();
                            if *self.peek_kind() != TokenKind::RBracket {
                                premises = self.parse_ident_list()?;
                            }
                            self.expect_token(TokenKind::RBracket)?;
                            self.expect_token(TokenKind::ColonEq)?;
                            let conclusion = self.parse_expr(&empty_bound)?;
                            let natural_text = self.expect_string()?;
                            derivation.push(DerivationStep {
                                id: step_id,
                                premises,
                                conclusion,
                                natural_text,
                            });
                        } else {
                            return Err(self.err_here(format!(
                                "expected 'adopt', 'claim', or 'step' inside stance, found {:?}",
                                self.peek_kind()
                            )));
                        }
                    }
                    self.expect_token(TokenKind::RBrace)?;
                    stances.push(Stance {
                        id,
                        name,
                        adopted_postulates,
                        claims: stance_claims,
                        derivation,
                    });
                }
                other => {
                    return Err(self.err_here(format!(
                        "unknown top-level declaration '{other}'"
                    )));
                }
            }
        }

        let title = title.ok_or_else(|| self.err_here("missing required 'title' declaration"))?;

        Ok(Document {
            schema_version: schema_version.unwrap_or_else(|| CURRENT_SCHEMA_VERSION.to_string()),
            title,
            description,
            sorts,
            enums,
            symbols,
            definitions,
            postulates,
            claims,
            stances,
        })
    }

    fn parse_ident_list(&mut self) -> Result<Vec<String>, SyntaxError> {
        let mut out = vec![self.expect_ident()?];
        while *self.peek_kind() == TokenKind::Comma {
            self.bump();
            out.push(self.expect_ident()?);
        }
        Ok(out)
    }

    fn parse_sort(&mut self) -> Result<Sort, SyntaxError> {
        if self.is_kw("Bool") {
            self.bump();
            Ok(Sort::Bool)
        } else if self.is_kw("Int") {
            self.bump();
            Ok(Sort::Int)
        } else if self.is_kw("Real") {
            self.bump();
            Ok(Sort::Real)
        } else if self.is_kw("enum") {
            self.bump();
            let name = self.expect_ident()?;
            Ok(Sort::Enum { name })
        } else {
            let name = self.expect_ident()?;
            Ok(Sort::Domain { name })
        }
    }

    fn parse_typed_params(&mut self) -> Result<Vec<TypedParam>, SyntaxError> {
        let mut params = Vec::new();
        loop {
            let name = self.expect_ident()?;
            self.expect_token(TokenKind::Colon)?;
            let sort = self.parse_sort()?;
            params.push(TypedParam { name, sort });
            if *self.peek_kind() == TokenKind::Comma {
                self.bump();
            } else {
                break;
            }
        }
        Ok(params)
    }

    fn parse_expr(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        if self.is_kw("forall") {
            self.bump();
            self.expect_token(TokenKind::LParen)?;
            let vars = self.parse_typed_params()?;
            self.expect_token(TokenKind::RParen)?;
            self.expect_token(TokenKind::Dot)?;
            let mut inner = bound.clone();
            for v in &vars {
                inner.insert(v.name.clone());
            }
            let body = self.parse_expr(&inner)?;
            return Ok(Expr::Forall {
                vars,
                body: Box::new(body),
            });
        }
        if self.is_kw("exists") {
            self.bump();
            self.expect_token(TokenKind::LParen)?;
            let vars = self.parse_typed_params()?;
            self.expect_token(TokenKind::RParen)?;
            self.expect_token(TokenKind::Dot)?;
            let mut inner = bound.clone();
            for v in &vars {
                inner.insert(v.name.clone());
            }
            let body = self.parse_expr(&inner)?;
            return Ok(Expr::Exists {
                vars,
                body: Box::new(body),
            });
        }
        if self.is_kw("if") {
            self.bump();
            let cond = self.parse_expr(bound)?;
            self.expect_kw("then")?;
            let then_branch = self.parse_expr(bound)?;
            self.expect_kw("else")?;
            let else_branch = self.parse_expr(bound)?;
            return Ok(Expr::Ite {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: Box::new(else_branch),
            });
        }
        self.parse_iff(bound)
    }

    fn parse_iff(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        let left = self.parse_implies(bound)?;
        if *self.peek_kind() == TokenKind::IffArrow {
            self.bump();
            let right = self.parse_implies(bound)?;
            Ok(Expr::Iff {
                left: Box::new(left),
                right: Box::new(right),
            })
        } else {
            Ok(left)
        }
    }

    fn parse_implies(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        let premise = self.parse_or(bound)?;
        if *self.peek_kind() == TokenKind::FatArrow {
            self.bump();
            let conclusion = self.parse_implies(bound)?;
            Ok(Expr::Implies {
                premise: Box::new(premise),
                conclusion: Box::new(conclusion),
            })
        } else {
            Ok(premise)
        }
    }

    fn parse_or(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        let first = self.parse_and(bound)?;
        if *self.peek_kind() != TokenKind::OrOr {
            return Ok(first);
        }
        let mut args = vec![first];
        while *self.peek_kind() == TokenKind::OrOr {
            self.bump();
            args.push(self.parse_and(bound)?);
        }
        Ok(Expr::Or { args })
    }

    fn parse_and(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        let first = self.parse_cmp(bound)?;
        if *self.peek_kind() != TokenKind::AndAnd {
            return Ok(first);
        }
        let mut args = vec![first];
        while *self.peek_kind() == TokenKind::AndAnd {
            self.bump();
            args.push(self.parse_cmp(bound)?);
        }
        Ok(Expr::And { args })
    }

    fn parse_cmp(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        let left = self.parse_add(bound)?;
        match self.peek_kind() {
            TokenKind::EqEq => {
                self.bump();
                let right = self.parse_add(bound)?;
                Ok(Expr::Eq {
                    left: Box::new(left),
                    right: Box::new(right),
                })
            }
            TokenKind::Lt => {
                self.bump();
                let right = self.parse_add(bound)?;
                Ok(Expr::Lt {
                    left: Box::new(left),
                    right: Box::new(right),
                })
            }
            TokenKind::Le => {
                self.bump();
                let right = self.parse_add(bound)?;
                Ok(Expr::Le {
                    left: Box::new(left),
                    right: Box::new(right),
                })
            }
            TokenKind::Gt => {
                self.bump();
                let right = self.parse_add(bound)?;
                Ok(Expr::Gt {
                    left: Box::new(left),
                    right: Box::new(right),
                })
            }
            TokenKind::Ge => {
                self.bump();
                let right = self.parse_add(bound)?;
                Ok(Expr::Ge {
                    left: Box::new(left),
                    right: Box::new(right),
                })
            }
            _ => Ok(left),
        }
    }

    fn parse_add(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        let first = self.parse_mul(bound)?;
        if *self.peek_kind() == TokenKind::Plus {
            let mut args = vec![first];
            while *self.peek_kind() == TokenKind::Plus {
                self.bump();
                args.push(self.parse_mul(bound)?);
            }
            let mut acc = Expr::Add { args };
            while *self.peek_kind() == TokenKind::Minus {
                self.bump();
                let right = self.parse_mul(bound)?;
                acc = Expr::Sub {
                    left: Box::new(acc),
                    right: Box::new(right),
                };
            }
            Ok(acc)
        } else if *self.peek_kind() == TokenKind::Minus {
            let mut acc = first;
            while *self.peek_kind() == TokenKind::Minus {
                self.bump();
                let right = self.parse_mul(bound)?;
                acc = Expr::Sub {
                    left: Box::new(acc),
                    right: Box::new(right),
                };
            }
            Ok(acc)
        } else {
            Ok(first)
        }
    }

    fn parse_mul(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        let first = self.parse_unary(bound)?;
        if *self.peek_kind() == TokenKind::Star {
            let mut args = vec![first];
            while *self.peek_kind() == TokenKind::Star {
                self.bump();
                args.push(self.parse_unary(bound)?);
            }
            let mut acc = Expr::Mul { args };
            while *self.peek_kind() == TokenKind::Slash {
                self.bump();
                let right = self.parse_unary(bound)?;
                acc = Expr::Div {
                    left: Box::new(acc),
                    right: Box::new(right),
                };
            }
            Ok(acc)
        } else if *self.peek_kind() == TokenKind::Slash {
            let mut acc = first;
            while *self.peek_kind() == TokenKind::Slash {
                self.bump();
                let right = self.parse_unary(bound)?;
                acc = Expr::Div {
                    left: Box::new(acc),
                    right: Box::new(right),
                };
            }
            Ok(acc)
        } else {
            Ok(first)
        }
    }

    fn parse_unary(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        if *self.peek_kind() == TokenKind::Bang {
            self.bump();
            let arg = self.parse_unary(bound)?;
            return Ok(Expr::Not { arg: Box::new(arg) });
        }
        if *self.peek_kind() == TokenKind::Minus {
            let minus_tok = self.bump();
            return match self.bump() {
                Token {
                    kind: TokenKind::IntLit(v),
                    ..
                } => Ok(Expr::IntLit { value: -v }),
                Token {
                    kind: TokenKind::RealLit(v),
                    ..
                } => Ok(Expr::RealLit { value: -v }),
                other => Err(SyntaxError::new(
                    minus_tok.line,
                    minus_tok.col,
                    format!(
                        "unary '-' only applies to numeric literals, found {:?}",
                        other.kind
                    ),
                )),
            };
        }
        self.parse_atom(bound)
    }

    fn parse_atom(&mut self, bound: &HashSet<String>) -> Result<Expr, SyntaxError> {
        match self.peek_kind().clone() {
            TokenKind::LParen => {
                self.bump();
                let inner = self.parse_expr(bound)?;
                self.expect_token(TokenKind::RParen)?;
                Ok(inner)
            }
            TokenKind::IntLit(value) => {
                self.bump();
                Ok(Expr::IntLit { value })
            }
            TokenKind::RealLit(value) => {
                self.bump();
                Ok(Expr::RealLit { value })
            }
            TokenKind::Ident(name) => {
                self.bump();
                if name == "true" {
                    return Ok(Expr::BoolLit { value: true });
                }
                if name == "false" {
                    return Ok(Expr::BoolLit { value: false });
                }
                if *self.peek_kind() == TokenKind::ColonColon {
                    self.bump();
                    let variant = self.expect_ident()?;
                    return Ok(Expr::EnumLit {
                        sort: name,
                        variant,
                    });
                }
                if *self.peek_kind() == TokenKind::LParen {
                    self.bump();
                    let mut args = Vec::new();
                    if *self.peek_kind() != TokenKind::RParen {
                        loop {
                            args.push(self.parse_expr(bound)?);
                            if *self.peek_kind() == TokenKind::Comma {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                    }
                    self.expect_token(TokenKind::RParen)?;
                    if name == "and" {
                        return Ok(Expr::And { args });
                    }
                    if name == "or" {
                        return Ok(Expr::Or { args });
                    }
                    return Ok(Expr::App { symbol: name, args });
                }
                if bound.contains(&name) {
                    Ok(Expr::Var { name })
                } else {
                    Ok(Expr::App {
                        symbol: name,
                        args: vec![],
                    })
                }
            }
            other => Err(self.err_here(format!("expected expression, found {other:?}"))),
        }
    }
}

/// Resolve bare `Sort::Domain { name }` references to `Sort::Enum { name }`
/// when `name` is declared as an `enum` (and not also as a `sort`) in the document.
/// This lets users write `x : Policy` as well as `x : enum Policy` in `.post` files.
fn resolve_bare_enum_sorts(doc: &mut Document) {
    let domain_sorts: HashSet<String> = doc.sorts.iter().map(|s| s.name.clone()).collect();
    let enum_sorts: HashSet<String> = doc
        .enums
        .iter()
        .map(|e| e.name.clone())
        .filter(|name| !domain_sorts.contains(name))
        .collect();
    if enum_sorts.is_empty() {
        return;
    }

    let resolve_sort = |sort: &mut Sort| {
        if let Sort::Domain { name } = sort
            && enum_sorts.contains(name)
        {
            *sort = Sort::Enum { name: name.clone() };
        }
    };

    fn resolve_expr(expr: &mut Expr, resolve_sort: &impl Fn(&mut Sort)) {
        match expr {
            Expr::BoolLit { .. }
            | Expr::IntLit { .. }
            | Expr::RealLit { .. }
            | Expr::EnumLit { .. }
            | Expr::Var { .. } => {}
            Expr::Not { arg } => resolve_expr(arg, resolve_sort),
            Expr::And { args }
            | Expr::Or { args }
            | Expr::Add { args }
            | Expr::Mul { args }
            | Expr::App { args, .. } => {
                for a in args {
                    resolve_expr(a, resolve_sort);
                }
            }
            Expr::Implies { premise, conclusion } => {
                resolve_expr(premise, resolve_sort);
                resolve_expr(conclusion, resolve_sort);
            }
            Expr::Iff { left, right }
            | Expr::Eq { left, right }
            | Expr::Sub { left, right }
            | Expr::Div { left, right }
            | Expr::Lt { left, right }
            | Expr::Le { left, right }
            | Expr::Gt { left, right }
            | Expr::Ge { left, right } => {
                resolve_expr(left, resolve_sort);
                resolve_expr(right, resolve_sort);
            }
            Expr::Ite {
                cond,
                then_branch,
                else_branch,
            } => {
                resolve_expr(cond, resolve_sort);
                resolve_expr(then_branch, resolve_sort);
                resolve_expr(else_branch, resolve_sort);
            }
            Expr::Forall { vars, body } | Expr::Exists { vars, body } => {
                for v in vars {
                    resolve_sort(&mut v.sort);
                }
                resolve_expr(body, resolve_sort);
            }
        }
    }

    for sym in &mut doc.symbols {
        for p in &mut sym.params {
            resolve_sort(p);
        }
        resolve_sort(&mut sym.return_sort);
    }
    for def in &mut doc.definitions {
        for p in &mut def.params {
            resolve_sort(&mut p.sort);
        }
        resolve_sort(&mut def.return_sort);
        resolve_expr(&mut def.body, &resolve_sort);
    }
    for post in &mut doc.postulates {
        resolve_expr(&mut post.formula, &resolve_sort);
    }
    for claim in &mut doc.claims {
        resolve_expr(&mut claim.formula, &resolve_sort);
    }
    for stance in &mut doc.stances {
        for step in &mut stance.derivation {
            resolve_expr(&mut step.conclusion, &resolve_sort);
        }
    }
}

/// Parse a `.post` surface syntax string into a typed IR `Document`.
pub fn parse_post(input: &str) -> Result<Document, SyntaxError> {
    let tokens = tokenize(input)?;
    let mut parser = Parser::new(tokens);
    let mut doc = parser.parse_document()?;
    resolve_bare_enum_sorts(&mut doc);
    Ok(doc)
}
