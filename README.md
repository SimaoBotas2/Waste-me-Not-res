# Waste me Not: Entregável 3 (Formal Proof)

Especificação formal em Dafny das funcionalidades críticas da aplicação **Waste me Not**, que liga produtores com excedente de fruta a compradores da mesma zona.

Trabalho do Entregável 3 de Requisitos e Especificação de Software 2026 (Coimbra), feito por Daniel Ribeiro, João Neto e Simão Carvalho.

## O que está aqui

Três funcionalidades críticas do Entregável 2, especificadas por contratos (pré-condições, pós-condições e invariantes) e verificadas com o Dafny, sobre um modelo de dados partilhado:

1. **UC01 — Criar anúncio:** um anúncio só é publicado completo, com quantidade e preço válidos, e nunca fica ativo depois de expirar.
2. **UC10 — Avaliar:** só se avalia uma encomenda entregue, entre participantes, com nota de 1 a 5 e sem repetições; a média mantém-se coerente.
3. **UC15 — Negociar preço:** as partes respondem à vez, há no máximo uma negociação aberta por anúncio e comprador, e a encomenda usa o preço aceite.

## Como verificar

Requer o [Dafny](https://dafny.org) 4.11.0 (extensão para VS Code ou linha de comandos).

```
dafny verify src/WasteMeNot.dfy
dafny run src/WasteMeNot.dfy
```

Resultado esperado da verificação: `108 verified, 0 errors` (cerca de 35 s). O programa corre 33 cenários: 14 do UC01, 8 do UC10, 10 do UC15 e um cenário integrado UC01 → UC15 → UC10.

## Estrutura

- `src/WasteMeNot.dfy`: modelo, contratos, implementação e cenários BDD com `assert`
- `docs/`: notas de trabalho de cada funcionalidade e guia do modelo partilhado

O relatório final é entregue em PDF, junto com esta pasta.

## Ramos

O desenvolvimento fez-se em ramos, integrados em `main`.
