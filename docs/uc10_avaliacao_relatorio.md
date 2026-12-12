# Entregável 3 (Especificação Formal) — Contribuição de Simão Carvalho: UC10 (Avaliar)

**Projeto:** Waste me Not  
**Unidade Curricular:** Requisitos e Especificação de Software (MEI 2026/2027 • 1.º Semestre)  
**Responsável:** Simão Carvalho  
**Ramo Git:** `simao/uc10-avaliacao`  
**Artefacto Dafny:** [`src/WasteMeNot.dfy`](../src/WasteMeNot.dfy) (secção 5a e testes 6b)  
**Cenários BDD de origem (D2):** `UC10-avaliar.md` — histórias US-19, US-29 e US-30

> **Estado: RASCUNHO.** Os números da tabela FMEA (S, O, D) são estimativas minhas e têm de ser validados pelo grupo. A secção 5 (reflexão sobre IA) descreve o que aconteceu de facto durante o desenvolvimento, mas deve ser reescrita pelo autor, na primeira pessoa e com as suas palavras.

---

## 1. Justificação da Escolha de UC10 (Avaliar) e Análise de Risco

Das três funcionalidades escolhidas pelo grupo (UC01 Criar anúncio, UC10 Avaliar, UC15 Negociar preço), **UC10 — Avaliar** corresponde ao *Core Domain* BC3 (Avaliações e Confiança) do modelo de domínio do D2. Não é «um formulário de estrelas»: é o mecanismo que sustenta a **confiança** entre pessoas que não se conhecem, e as suas falhas são difíceis de ver e de corrigir depois de acontecerem.

1. **A confiança é o problema central do D1.** As histórias US-19 e US-30 têm origem em AM.26 e SM.9 e nas notas N9 e N11 do D1 («a confiança vem de avaliações e do boca-a-boca»). Se a média pública de estrelas puder ser manipulada ou ficar incoerente, a plataforma perde a única forma de um comprador decidir com quem lida.
2. **Integridade de um valor agregado (*Correctness*).** A média de um utilizador é uma função da soma e do número de avaliações. Um erro de uma unidade num dos dois campos deixa a média errada para sempre, sem que nenhum teste de interface o detete. Estes dois campos têm de mudar *em conjunto*, e isso é exatamente o tipo de propriedade que a verificação formal prova.
3. **Regras de elegibilidade com muitas condições cruzadas.** Só se avalia uma encomenda **entregue** (US-19.3, US-30.3), só quem **participou** na encomenda pode avaliar ou ser avaliado, ninguém se avalia a si próprio e cada par avaliador/avaliado só avalia uma vez por encomenda. São cinco regras que interagem com o estado da encomenda, partilhada com UC01 e UC15, e esquecer uma delas abre a porta a avaliações falsas.
4. **Dependência de outras funcionalidades.** UC10 só faz sentido depois de a encomenda estar `Entregue` (US-17). O modelo tem de garantir que avaliar **nunca altera** anúncios, encomendas ou negociações dos outros dois casos de uso (frame conditions).

### 1.1 Análise de Risco — Tabela FMEA (*Failure Mode and Effects Analysis*)

Escala: **S** (Severidade, 1–10), **O** (Ocorrência, 1–10), **D** (Dificuldade de Deteção, 1–10), **RPN** = S × O × D. *Valores propostos, a validar pelo grupo.*

| ID | Modo de Falha (UC10) | Causa Potencial | Efeito | S | O | D | RPN | Controlo Formal em Dafny |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **FM-UC10-1** | Avaliar uma encomenda ainda não entregue | Botão de avaliar visível antes da entrega (US-19.3) | Avaliações sobre produto que o comprador nunca recebeu | 8 | 6 | 6 | **288** | `DiagnosticoAvaliacao` devolve `AvEncomendaNaoEntregue`; invariante `[I8]` exige `estado == Entregue`. |
| **FM-UC10-2** | Nota fora da escala 1–5 (ou ausente) | Campo vazio ou valor inválido | Média pública fora de `[1, 5]` | 7 | 6 | 5 | **210** | Predicado `NotaEstrelasValida`; erro `AvNotaInvalida`; invariante `[I2]` (`total <= soma <= 5·total`). |
| **FM-UC10-3** | Média incoerente: soma e total desfasados | Atualizar só um dos dois campos | Média errada permanente, difícil de detetar | 9 | 4 | 8 | **288** | Pós-condição de `RegistarAvaliacao`: `somaEstrelas += nota` e `totalAvaliacoes += 1` no mesmo passo; `ensures Valid()`. |
| **FM-UC10-4** | Avaliação duplicada do mesmo par na mesma encomenda | Duplo clique ou reenvio | Média inflacionada ou prejudicada | 8 | 6 | 5 | **240** | `JaAvaliou` + erro `AvDuplicada`; unicidade em `[I8]`. |
| **FM-UC10-5** | Auto-avaliação ou avaliação por/para quem não participou | Falha de controlo de acesso | Avaliações falsas | 8 | 4 | 6 | **192** | Erros `AvAutoAvaliacao` e `AvNaoParticipante`; `ParticipouNaEncomenda` em `[I8]`. |
| **FM-UC10-6** | Avaliação sem sessão iniciada (UC14) | Sessão terminada | Ação não autenticada | 7 | 3 | 6 | **126** | Erro `AvSessaoNaoIniciada`. |
| **FM-UC10-7** | Efeito lateral: avaliar altera anúncios, encomendas ou negociações | Atualização indevida de estado partilhado | Corrupção de UC01 e UC15 | 9 | 3 | 8 | **216** | Frame conditions em `RegistarAvaliacao`: `anuncios`, `encomendas`, `negociacoes`, `rascunhos` iguais a `old(...)`. |

### 1.2 Preparação para Revisão Adversa entre Pares

- **Contra-argumento provável:** *«Avaliar é só guardar um número. Porque não formalizar o pagamento (UC08) em vez disto?»*
- **Resposta:** o risco do UC10 não está em guardar o número, mas em **mantê-lo coerente** com a média agregada e com o estado da encomenda, e em impedir avaliações ilegítimas. É uma propriedade global (invariante `[I2]`/`[I8]`) que os testes de exemplo não cobrem para todos os estados possíveis, mas que o verificador prova para todos. Concedemos que UC08 também é crítico; a escolha foi guiada pelos *Core Domains* do D2, onde BC3 é um dos três.

---

## 2. Arquitetura da Especificação Formal em Dafny

Tudo está no ficheiro único `src/WasteMeNot.dfy`, na classe centralizada `WasteMeNot` (modelo de dados partilhado, Tutorial 3, Secção 3). O UC10 acrescenta, sem alterar `Valid()` nem os tipos do modelo base:

| Elemento | Papel |
| :--- | :--- |
| `ErroAvaliacao` | Códigos de resultado (`AvOk`, `AvSessaoNaoIniciada`, `AvEncomendaInexistente`, `AvEncomendaNaoEntregue`, `AvNaoParticipante`, `AvAutoAvaliacao`, `AvNotaInvalida`, `AvDuplicada`). Prefixo `Av` para não colidir com `ErroAnuncio`. |
| `JaAvaliou(eid, avaliador, avaliado)` | Predicado: já existe avaliação do mesmo par nesta encomenda. |
| `DiagnosticoAvaliacao(...)` | Função que devolve o **primeiro** motivo de recusa, por ordem, ou `AvOk`. Usada nos contratos para descrever todos os casos de erro de uma só vez. |
| `RegistarAvaliacao(...)` | Método principal do UC10. Contrato: recusa ⇒ nada muda; sucesso ⇒ uma avaliação nova com ID fresco e média do avaliado atualizada. |
| `AtribuirTransportador`, `MarcarEncomendaConfirmada`, `MarcarEncomendaEntregue` | Auxiliares do ciclo de vida da encomenda; sem eles não havia forma de chegar a `Entregue` nem de ter um transportador (Contexto do BDD). |

### 2.1 Evidência de Verificação e Execução

- Ferramenta: Dafny 4.11.0 (Windows).
- `dafny verify src/WasteMeNot.dfy` → **69 verificados, 0 erros** (inclui UC01 e UC10).
- `dafny run src/WasteMeNot.dfy` → executa os 13 cenários de UC01 e os 8 de UC10, todos com sucesso.
- O contexto de teste `PrepararContextoUC10` leva cerca de 1 minuto a verificar, por isso tem `{:timeLimit 200}`.

### 2.2 Testes BDD Executáveis (`Test_UC10_*`)

| Teste | Cenário BDD (D2) ou regra verificada |
| :--- | :--- |
| `Test_UC10_Cenario1_FluxoPrincipal_AvaliarProdutor` | Fluxo principal: Teresa avalia o António com 5 estrelas; média atualizada |
| `Test_UC10_Cenario2_Alternativa_AvaliarTransportador` | Extensão 1a: Teresa avalia também o Rui na mesma encomenda |
| `Test_UC10_Cenario3_Alternativa_ProdutorAvaliaComprador` | Variante do ator: António avalia a Teresa |
| `Test_UC10_Cenario5_Excecao_DesistirAntesDeSubmeter` | Extensão 2a: sem submissão, nada é registado |
| `Test_UC10_Cenario6_Excecao_EncomendaNaoEntregue` | Encomenda `Confirmada` ⇒ recusa; depois de `Entregue` já avalia |
| `Test_UC10_Cenario7_Excecao_AvaliacaoSemNotaValida` | Nota 0 e 6 recusadas; 1 e 5 aceites (fronteiras) |
| `Test_UC10_Cenario8_Negativos_AutoDuplicadoNaoParticipanteSemSessao` | Regras de `[I8]` e sessão (UC14), sem mudar o estado |
| `Test_UC10_Cenario9_MediaCoerenteComVariasAvaliacoes` | Duas avaliações ao António (5 e 3): soma 8, total 2 |

---

## 3. Rastreabilidade Inversa (Dafny → Linguagem Natural → BDD / US)

| Cláusula Dafny | Linguagem natural | BDD / US |
| :--- | :--- | :--- |
| `DiagnosticoAvaliacao(...) == AvEncomendaNaoEntregue` | Só se avalia depois de a encomenda estar entregue | Cenário «encomenda ainda não entregue»; US-19.3, US-30.3 |
| `!NotaEstrelasValida(nota)` ⇒ `AvNotaInvalida` | A nota tem de ser de 1 a 5 estrelas | Cenário «avaliação sem nota»; US-19.1 |
| `ensures ... somaEstrelas + nota, totalAvaliacoes + 1` | A média pública de estrelas do avaliado é atualizada | Fluxo principal; US-19.1, US-19.2, US-30.1 |
| `ParticipouNaEncomenda` (avaliador e avaliado) | Só participantes da encomenda se avaliam | US-19.3 (nunca comprei a este produtor) |
| `avaliadorId == avaliadoId` ⇒ `AvAutoAvaliacao` | Ninguém se avalia a si próprio | `[I8]` (regra de integridade, sem cenário BDD direto) |
| `JaAvaliou` ⇒ `AvDuplicada` | Cada par avalia uma só vez por encomenda | `[I8]` (sem cenário BDD direto) |
| `ensures anuncios == old(anuncios)` e restantes frames | Avaliar não altera anúncios, encomendas nem negociações | Garantia mínima; interação com UC01/UC15 |
| `ensures Valid()` | O sistema fica sempre consistente | Invariantes `[I2]` e `[I8]`; invariante «Avaliação entre pessoas» do modelo de domínio do D2 |

---

## 4. Pressupostos, Ambiguidades e Omissões Deliberadas

**(a) Pressupostos**
1. A nota é um inteiro entre 1 e 5, e a média é guardada como par (soma, total) em aritmética inteira exata, sem divisão.
2. Mudar o estado da encomenda (`Pendente → Confirmada → Entregue`) é modelado sem ator (não se verifica quem confirma ou entrega); o foco é a avaliação.
3. O comentário é um `string` livre, sem restrições.

**(b) Ambiguidades do D2**
1. US-19.3 e US-30.3 dizem que «a aplicação não deixa» avaliar antes da entrega; o BDD não distingue encomenda inexistente de não entregue. Modelámos erros separados.
2. O D2 não diz se um participante pode corrigir ou apagar uma avaliação. Assumimos que **não**.

**(c) O que o modelo omite deliberadamente**
1. **Avaliação da frescura do produto** (extensão 2b do BDD, US-29): exige um tipo novo (frescura, estado, pesticidas) e mexer no modelo partilhado, que afeta UC01 e UC15. Fica fora; os outros 6 cenários estão cobertos. *A confirmar com o grupo.*
2. Apresentação do comentário no perfil, ordenação de avaliações e média arredondada para exibição.

---

## 5. Reflexão sobre o Uso de IA

*(A reescrever pelo autor. Abaixo está o que aconteceu de facto.)*

A IA (Claude) foi usada para escrever os contratos, a implementação e os testes do UC10, partindo do BDD do D2 e do modelo base do Daniel. Como o verificador é o árbitro, cada proposta foi corrida com `dafny verify`. A primeira versão dos contratos e da implementação verificou à primeira, mas os **testes** falharam de três formas:

1. **Asserção do duplicado não provada.** O teste «a Teresa avalia o António duas vezes» pedia ao Dafny que provasse `AvDuplicada` na segunda chamada. O verificador respondeu `assertion might not hold`, porque `JaAvaliou` é um existencial e o Dafny não encontrava sozinho a testemunha. **Correção:** acrescentar, antes da segunda chamada, um `assert` que identifica a avaliação acabada de registar (`avD1.value in sys.avaliacoes && ... encomendaId == eid && ...`) e depois `assert sys.JaAvaliou(...)`.
2. **Timeout no contexto de teste.** A primeira versão de `PrepararContextoUC10` tinha pós-condições muito fortes (igualdade de conjuntos de chaves e um `forall` sobre todos os utilizadores) e o verificador excedeu os 30 s. **Correção:** trocar por afirmações pontuais e acrescentar `{:timeLimit 200}`.
3. **Pós-condição não provável.** A IA incluiu `sys.proximaAvaliacaoId == 0` no contexto de teste. Os métodos do UC01 não prometem preservar esse contador, por isso o verificador rejeitou. **Correção:** remover a pós-condição, porque nenhum teste dependia dela.

**Lição:** a IA acertou nos contratos, mas as suas propostas para os *testes* assumiam factos que o verificador não conseguia derivar. A resposta do verificador (qual a linha, qual a cláusula) foi o que permitiu corrigir; sem ele, o teste do duplicado teria parecido correto.
