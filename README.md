# Waste me Not: Entregável 3 (Formal Proof)

Especificação formal em Dafny das funcionalidades críticas da aplicação **Waste me Not**, que liga produtores com excedente de fruta a compradores da mesma zona.

Trabalho do Entregável 3 de Requisitos e Especificação de Software 2026 (Coimbra), feito por Daniel Ribeiro, João Neto e Simão Carvalho.

## O que está aqui

Duas funcionalidades críticas do Entregável 2, especificadas por contratos (pré-condições, pós-condições e invariantes) e verificadas com o Dafny:

1. **Encomendar:** a quantidade encomendada nunca excede a disponível e o pagamento fica retido até o comprador receber.
2. **Pagamento:** o valor é libertado ao produtor quando o comprador marca a encomenda como recebida, e devolvido se o produtor recusa, cancela ou não responde em 24 horas.

> As duas funcionalidades estão sujeitas à confirmação do grupo.

## Como verificar

Requer o [Dafny](https://dafny.org) (extensão para VS Code ou linha de comandos).

```
dafny verify <ficheiro>.dfy
```

Só conta como entrega o que passa no verificador sem erros.

## Estrutura

- `src/`: código Dafny (modelo, contratos, implementação e testes com `assert`)
- `docs/`: relatório em PDF (escolha das funcionalidades, rastreabilidade inversa, reflexão sobre IA e conclusão)

## Ramos

O desenvolvimento faz-se em ramos e funde-se tudo em `main` antes da entrega.
