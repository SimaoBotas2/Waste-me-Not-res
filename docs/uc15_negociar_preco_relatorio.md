# Entregável 3 (Especificação Formal) — Contribuição de João Neto: UC15 (Negociar preço)

**Projeto:** Waste me Not  
**Unidade Curricular:** Requisitos e Especificação de Software (MEI 2026/2027 • 1.º Semestre)  
**Responsável:** João Neto  
**Artefacto Dafny:** [`src/WasteMeNot.dfy`](../src/WasteMeNot.dfy) (modelo partilhado, métodos UC15 e cenários BDD)  
**Guia de integração:** [`docs/guia_modelo_base_equipa.md`](guia_modelo_base_equipa.md)  
**Referências de domínio:** D2, BC2 (Negociação de Preço) e US-28; UC15 — Negociar preço

> **Estado: RASCUNHO.** Segundo confirmação do responsável, a verificação Dafny foi concluída com sucesso. Os valores da FMEA são estimativas para revisão do grupo. A reflexão sobre IA deve ser revista pelo responsável e escrita na primeira pessoa.

---

## 1. Justificação da Escolha de UC15 e Análise de Risco

UC15 — **Negociar preço** corresponde ao BC2, *Negociação de Preço*, um dos *Core Domains* identificados no modelo de domínio do D2. A negociação altera os termos económicos de uma encomenda e liga o anúncio, o comprador, o produtor e o stock. Por isso, erros na autorização, na alternância de turnos ou no preço aceite podem criar compromissos inconsistentes.

1. **Integridade do acordo:** o preço utilizado na encomenda deve ser o último valor aceite pelas partes, não o preço inicial do anúncio nem uma contraproposta anterior.
2. **Autorização e participação:** apenas comprador e produtor envolvidos podem negociar; a sessão tem de estar ativa.
3. **Alternância de turnos:** quem enviou a última proposta não pode responder à própria proposta. Aceitação e rejeição também respeitam o turno.
4. **Unicidade e ciclo de vida:** não deve haver mais do que uma negociação aberta para o mesmo anúncio e comprador. Uma negociação convertida em encomenda deve ficar fechada para impedir duplicação.
5. **Conservação do estado:** uma operação recusada não deve alterar propostas, encomendas nem stock. A encomenda negociada reserva a quantidade acordada no stock disponível.

Estas regras envolvem múltiplos estados e dados partilhados com UC01 e UC10. Especificá-las com contratos e invariantes reduz a dependência de testes que verificam apenas exemplos isolados.

### 1.1 Análise de Risco — FMEA

Escala proposta: **S** (Severidade), **O** (Ocorrência), **D** (Dificuldade de deteção), cada uma de 1 a 10. **RPN = S × O × D.** Valores indicativos; validar com o grupo.

| ID | Modo de falha | Causa potencial | Efeito | S | O | D | RPN | Controlo modelado |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **FM-UC15-1** | Encomenda usa preço diferente do aceite | Usar preço do anúncio ou valor antigo | Compromisso económico divergente do acordo | 9 | 4 | 7 | **252** | `CriarEncomendaNegociada` passa `precoPropostoCentimos` a `CriarEncomendaPendente`; pós-condições relacionam o preço da encomenda com o acordado. |
| **FM-UC15-2** | Utilizador não participante altera uma negociação | Falha de autorização | Alteração fraudulenta ou disputa entre utilizadores | 9 | 3 | 7 | **189** | Diagnósticos verificam sessão, papel/participação e identidade do comprador ou produtor antes da transição. |
| **FM-UC15-3** | Mesmo participante responde à própria proposta | Verificação de turno ausente ou incorreta | Acordo unilateral ou ciclo inválido | 8 | 5 | 6 | **240** | `DiagnosticoContraproposta` e `DiagnosticoAceitarProposta` comparam o utilizador a `ultimoProponenteId`; rejeição/retirada também verificam o turno. |
| **FM-UC15-4** | Duas negociações abertas para o mesmo anúncio e comprador | Reenvio, concorrência ou ausência de controlo de duplicados | Propostas ambíguas ou conflito no preço final | 8 | 4 | 6 | **192** | `JaExisteNegociacaoAberta` e invariante `[I9]`; erro `NgJaExisteNegociacaoAberta`. |
| **FM-UC15-5** | Conversão duplicada da negociação em encomenda | Repetição da ação após aceite/conversão | Reserva de stock duplicada e múltiplas encomendas | 9 | 4 | 6 | **216** | Estado `Encomendada` fecha a negociação; o diagnóstico só permite criar encomenda no estado `Aceite`; cenário BDD testa repetição. |
| **FM-UC15-6** | Quantidade encomendada excede stock ou é inválida | Validação de stock/quantidade incompleta | Stock negativo ou encomenda impossível | 9 | 4 | 5 | **180** | `DiagnosticoEncomendaNegociada` valida `QuantidadeValida` e disponibilidade; `CriarEncomendaPendente` conserva o invariante de stock `[I4]`. |
| **FM-UC15-7** | Falha altera estado apesar de operação recusada | Atualização antes das validações ou frame incompleto | Corrupção do estado partilhado | 8 | 3 | 7 | **168** | Contratos de falha preservam mapas e contador de encomendas; testes comparam estado antes/depois. |

### 1.2 Revisão adversa entre pares

- **Objeção provável:** *«A negociação é apenas trocar mensagens; porquê formalizar este caso em vez de uma funcionalidade com pagamento?»*
- **Resposta:** UC15 não é só comunicação. Determina o valor monetário usado na encomenda e o stock que fica reservado. O estado aceite tem de ser consistente com o acordo, os participantes e o anúncio, e a conversão não pode ocorrer duas vezes. UC08 e o processamento de pagamentos continuam relevantes, mas UC15 é um *Core Domain* próprio no D2 e os seus invariantes influenciam diretamente a encomenda partilhada com UC01 e UC10.

---

## 2. Arquitetura da Especificação Formal em Dafny

UC15 está implementado na classe `WasteMeNot`, dentro do ficheiro partilhado. O modelo mantém uma única fonte de verdade para anúncios, utilizadores, encomendas e negociações.

| Elemento | Responsabilidade |
| :--- | :--- |
| `Negociacao` | Regista anúncio, comprador, produtor, preço inicial, preço atualmente proposto, último proponente e estado. |
| `EstadoNegociacao` | `Aberta`, `Contraproposta`, `Aceite`, `Rejeitada`, `Retirada` ou `Encomendada`. |
| `NegociacaoAberta(n)` | Considera abertas apenas `Aberta` e `Contraproposta`. |
| `JaExisteNegociacaoAberta(aid, compradorId)` | Deteta negociação aberta para o mesmo par anúncio/comprador. |
| `Valid()` — `[I9]` | Impõe integridade dos preços e participantes e unicidade de negociação aberta por anúncio/comprador. |
| `Diagnostico*` | Calcula o primeiro motivo de recusa para cada operação. Os métodos usam esse resultado para alinhar comportamento e contrato. |
| Métodos UC15 | Criam proposta, enviam contraproposta, aceitam, rejeitam, retiram e convertem a negociação aceite em encomenda. |

Todas as operações de UC15 requerem `Valid()` e restabelecem `Valid()`. As condições de fronteira especificam que dados não relacionados — por exemplo relógio, sessões, avaliações e anúncios — permanecem inalterados.

### 2.1 Regras de operação e transições

1. **Proposta inicial:** comprador autenticado propõe preço diferente do anunciado para anúncio visível. O sistema cria ID de negociação e estado `Aberta`.
2. **Contraproposta:** só o outro participante pode propor novo preço. Atualiza o preço, o último proponente e o estado para `Contraproposta`.
3. **Aceitação:** o participante oposto ao último proponente aceita; estado passa a `Aceite`.
4. **Rejeição:** o produtor pode rejeitar quando é a sua vez; estado passa a `Rejeitada`.
5. **Desistência:** o comprador pode retirar a negociação quando é a sua vez; estado passa a `Retirada`.
6. **Conversão em encomenda:** apenas uma negociação `Aceite` pode gerar encomenda. A encomenda recebe o preço atualmente aceite, reserva stock e fecha a negociação como `Encomendada`.

O preço é representado em cêntimos inteiros (`120` = `1,20 €`). O modelo admite preço zero porque reutiliza `PrecoValido(p)`, definido como `p >= 0`; não modela pagamento ou liquidação financeira.

### 2.2 Erros e validações principais

Os diagnósticos distinguem, entre outros, sessão ausente, papel de comprador inválido, anúncio/negociação inexistente, anúncio indisponível, preço inválido ou igual ao preço atual, proposta aberta duplicada, participante inválido, turno incorreto, negociação fechada/não aceite, quantidade inválida e stock insuficiente. A ordem das condições no diagnóstico define o erro devolvido quando mais do que uma regra poderia falhar.

### 2.3 Cenários BDD executáveis

| Teste | Comportamento coberto |
| :--- | :--- |
| `Test_UC15_FluxoPrincipal_AceitarContrapropostaEEncomendar` | Proposta inicial, contraproposta do produtor, aceitação do comprador e encomenda com preço acordado e reserva de stock. |
| `Test_UC15_EncomendaNegociadaDuplicadaNaoAlteraEstado` | Segunda conversão recusada; encomendas e stock não mudam. |
| `Test_UC15_ContrapropostaDoComprador` | Comprador responde à contraproposta do produtor; produtor aceita o preço final. |
| `Test_UC15_RejeitarMantemEncomendaAoPrecoListado` | Rejeição encerra negociação; encomenda normal mantém o preço listado. |
| `Test_UC15_DesistenciaDoComprador` | Comprador retira proposta e estado passa a `Retirada`. |
| `Test_UC15_ValidacaoDePrecoTurnoESessao` | Preço negativo, preço igual ao anúncio, proposta duplicada, turno incorreto e sessão terminada. |
| `Test_UC15_Negativos_PapelEParticipante` | Produtor não pode propor (`NgUtilizadorNaoComprador`), comprador não pode rejeitar (`NgUtilizadorNaoProdutor`) e quem não participa não responde (`NgNaoParticipante`). |
| `Test_UC15_Negativos_QuantidadeStockEParticipante` | Quantidade 0 (`NgQuantidadeInvalida`), acima do stock (`NgStockInsuficiente`), comprador alheio ao acordo (`NgNaoParticipante`) e fronteira: encomendar todo o stock. |
| `Test_UC15_Conflito_AnuncioExpiraAposAceite` | Conflito UC01 ↔ UC15: o anúncio expira depois do aceite e a encomenda é recusada (`NgAnuncioIndisponivel`), sem reservar stock. |
| `Test_UC15_Conflito_AnuncioRetiradoAposAceite` | Conflito UC01 ↔ UC15: o produtor retira o anúncio depois do aceite e a encomenda é recusada (`NgAnuncioIndisponivel`). |

Os testes UC15 são chamados por `Main()`. A existência dos testes não equivale, por si só, a uma verificação bem-sucedida pelo Dafny.

---

## 3. Rastreabilidade Inversa (Dafny → Requisito → Cenário)

| Cláusula / símbolo | Regra em linguagem natural | Rastreabilidade |
| :--- | :--- | :--- |
| `DiagnosticoPropostaPreco` | Só comprador com sessão ativa pode propor preço para anúncio visível; preço tem de ser válido e diferente do anunciado. | UC15, US-28; validações de `Test_UC15_ValidacaoDePrecoTurnoESessao`. |
| `JaExisteNegociacaoAberta` e `[I9]` | Não pode haver mais do que uma negociação em curso para o mesmo anúncio/comprador. | BC2 / US-28; cenário de proposta duplicada. |
| `DiagnosticoContraproposta` | Apenas participantes autenticados podem responder, alternando o turno; preço não pode ser negativo ou igual ao atual. | UC15, US-28; cenários de contraproposta e validação. |
| `DiagnosticoAceitarProposta` | Apenas o participante oposto ao último proponente pode aceitar uma negociação aberta. | UC15; fluxo principal e contraproposta do comprador. |
| `DiagnosticoRejeitarProposta` | O produtor participante só rejeita uma proposta aberta quando lhe cabe responder. | UC15; `Test_UC15_RejeitarMantemEncomendaAoPrecoListado`. |
| `DiagnosticoRetirarProposta` | O comprador participante pode desistir no seu turno; desistência fica distinta de rejeição. | UC15; `Test_UC15_DesistenciaDoComprador`. |
| `DiagnosticoEncomendaNegociada` → `NgAnuncioIndisponivel` | Um acordo aceite não permite encomendar se, entretanto, o anúncio expirou ou foi retirado. | Conflito UC01 ↔ UC15 (US-13.4, US-12); `Test_UC15_Conflito_*`. |
| `DiagnosticoEncomendaNegociada` | Só negociação aceite e anúncio visível, com quantidade válida e stock suficiente, pode gerar encomenda. | UC15; fluxo principal e teste de duplicação. |
| `precoAcordadoCentimos` na encomenda | A encomenda regista o preço aceite, não um valor recalculado ou o preço inicial por defeito. | BC2/BC4; fluxo principal. |
| Estado `Encomendada` e frame de falha | Conversão fecha a negociação; falha não altera encomenda nem stock. | Garantia mínima do UC15; teste de duplicação. |
| `ensures Valid()` | Cada operação mantém os invariantes do modelo partilhado. | `[I1]`–`[I9]`, especialmente `[I4]`, `[I7]` e `[I9]`. |

---

## 4. Pressupostos, Ambiguidades e Omissões Deliberadas

### (a) Pressupostos

1. Valores monetários são inteiros em cêntimos; não há arredondamento.
2. `PrecoValido` permite zero. Se o requisito de negócio exigir propostas estritamente positivas, essa regra deve ser decidida pelo grupo e formalizada sem alterar inadvertidamente a regra de preço dos anúncios.
3. Uma proposta inicial tem de ser diferente do preço anunciado; uma contraproposta tem de ser diferente do valor atualmente proposto.
4. O modelo considera sessão ativa e papel de comprador para a criação da proposta inicial. As operações de resposta verificam sessão e participação, e aplicam as regras de turno.
5. O aceite é um estado da negociação; a encomenda só é criada numa operação posterior.
6. A reserva de stock ocorre quando se cria a encomenda negociada, não quando se envia ou aceita uma proposta.

### (b) Ambiguidades a confirmar no D2 / com o grupo

1. O requisito de igualdade de preço está modelado como recusa (`NgPrecoIgualAoAnuncio` ou `NgPrecoIgualAoAtual`). Confirmar se a interface deveria antes tratar essa entrada como uma encomenda normal ao preço anunciado.
2. O modelo define rejeição apenas para o produtor e retirada apenas para o comprador. Confirmar se estes limites correspondem integralmente às alternativas descritas no BDD.
3. Não há prazo de expiração para uma negociação aberta nem limite ao número de contrapropostas.
4. A visibilidade do anúncio é revalidada na criação da encomenda. Confirma-se, assim, que uma negociação aceite não permite encomendar depois de o anúncio expirar ou ficar indisponível.

### (c) O que o modelo omite deliberadamente

1. Pagamento, retenção, reembolso, liquidação e divisão entre preço do produto e taxas de entrega.
2. Persistência, notificações, interface e concorrência distribuída entre sessões/dispositivos.
3. Histórico completo de mensagens/propostas; o modelo conserva apenas o preço atual e o último proponente.
4. Expiração automática da negociação, cancelamento da encomenda e política de alteração do anúncio durante negociação, para além do controlo de visibilidade na conversão.

---

## 5. Reflexão sobre o Uso de IA

> **A personalizar pelo responsável antes da entrega.** Este texto resume o processo observado e não substitui uma reflexão pessoal.

Foi usada assistência de IA para estruturar e rever a especificação e os cenários UC15 no modelo Dafny partilhado. Durante a integração, o verificador apontou acessos a mapas não provados, pós-condições e asserções não demonstradas, além de timeouts. O trabalho foi iterativo: comparar cada diagnóstico com contratos e invariantes, introduzir condições de fronteira ou pré-condições explícitas e reduzir obrigações de prova demasiado grandes. Em algumas iterações foi aumentado o limite de tempo. Segundo confirmação do responsável, a verificação final foi concluída com sucesso.

**Lição a refletir:** assistência de IA pode acelerar a redação e sugerir provas, mas não é evidência de correção. A saída do verificador e a revisão do responsável são necessárias; conclusões de sucesso só devem ser registadas após uma execução reproduzível.

---

## 6. Evidência de Verificação

Durante o desenvolvimento, foram reportados timeouts e obrigações de prova por resolver em diferentes métodos e testes do ficheiro partilhado. O responsável confirmou depois que executou a verificação Dafny e que terminou corretamente. O comando de verificação do projeto é:

```text
dafny verify src/WasteMeNot.dfy
```

Assim, a verificação Dafny é considerada concluída com sucesso segundo o responsável. A versão do Dafny, o número de declarações verificadas e a saída literal não foram registados aqui; acrescentá-los se forem necessários para evidência reproduzível. A verificação estática não substitui a execução dos cenários: `dafny run src/WasteMeNot.dfy` pode ser executado separadamente para confirmar `Main()`.
