# Entregável 3 (Especificação Formal) — Contribuição de Daniel Ribeiro: UC01 (Criar Anúncio) e Modelo Base

**Projeto:** Waste me Not  
**Unidade Curricular:** Requisitos e Especificação de Software (MEI 2026/2027 • 1.º Semestre)  
**Responsável:** Daniel Ribeiro (`2023208712` • `uc2023208712@student.uc.pt`)  
**Ramo Git:** `daniel/uc01-criar-anuncio`  
**Artefacto Dafny:** [`src/WasteMeNot.dfy`](../src/WasteMeNot.dfy)  
**Guia para integração da equipa (UC10 e UC15):** [`docs/guia_modelo_base_equipa.md`](guia_modelo_base_equipa.md)

---

## 1. Justificação da Escolha de UC01 (Criar Anúncio) e Análise de Risco

No âmbito da triagem de risco da Semana 10 (*Deciding what deserves formal treatment*), o grupo selecionou três funcionalidades correspondentes aos três *Core Domains* do Modelo de Domínio do Entregável 2 (Figura 4 do D2): **UC01 — Criar anúncio** (BC1 Banca de Mercado, Daniel), **UC10 — Avaliar** (BC3 Avaliações e Confiança, Simão) e **UC15 — Negociar preço** (BC2 Negociação de Preço, João).

A escolha de **UC01 — Criar anúncio** para tratamento formal em Dafny não resulta de ser um mero formulário de registo, mas sim de concentrar **riscos críticos de segurança (alimentar e privacidade física) e de correção estrutural em cascata**, sustentados diretamente pela evidência empírica dos Entregáveis 1 e 2:

1. **Segurança alimentar e perecibilidade do excedente (*Safety*):** O *Problem Statement* do D1 identifica *Entidades de segurança alimentar e regulação* como *stakeholder* de **impacto alto** e os *breakdowns* `FM.4`, `AM.13` e `PM.27` mostram que o excedente hortícola se estraga rapidamente. Se o sistema permitir publicar anúncios sem data limite futura ou sincronizar automaticamente um rascunho *offline* (`US-06`) cuja validade já expirou (`US-06.3`), um comprador pode adquirir produto impróprio para consumo.
2. **Fonte de verdade para todas as transações a jusante (*Correctness*):** Todo o ciclo operacional da plataforma — `UC08` (Encomendar), `UC15` (Negociar preço) e `UC10` (Avaliar) — depende da validade inicial do agregado `Anuncio` (BC1). Um anúncio publicado incompleto, com `quantidade <= 0`, com `preco < 0`, ou cuja criação corrompa anúncios previamente publicados (violando a *Garantia Mínima* do caso de uso de Cockburn `UC01`), invalida a invariante de conservação de stock (`qtdDisponivel >= 0`) e propaga falhas financeiras e de estado para toda a aplicação.
3. **Vulnerabilidade comprovada na Avaliação Heurística do D1 (4/10) e perfil da persona António:** Na avaliação heurística de Nielsen realizada no Entregável 1 (Secção 8.1, pp. 20–21), o fluxo «Criar anúncio» obteve apenas **4/10** (a pior cotação da aplicação, face a 6/10 em «Encomendar»), falhando em quatro heurísticas diretamente ligadas à correção: *Prevenção de erros (0/1)*, *Reconhecimento em vez de memorização (0/1)*, *Visibilidade do estado do sistema (0/1)* e *Ajudar a reconhecer, diagnosticar e recuperar de erros (0/1)*. Somando o perfil da persona *António* (62 anos, baixa literacia digital, sem rede móvel na horta — `AM.24`, `PM.29`), o sistema não pode confiar na disciplina do utilizador: as garantias de integridade têm de ser provadas matematicamente no núcleo de domínio.
4. **Concorrência temporal no modo *offline* (`US-06`) e falha no reconhecimento por fotografia (`UC02` / `US-01.2`):** O produtor pode preparar anúncios sem rede (`PorEnviar`) e enfrentar fotografias desfocadas onde `UC02` não devolve sugestão. A transição assíncrona entre *offline* e *online*, bem como a preservação de dados já preenchidos perante falha de imagem, constituem pontos de falha subtis que testes manuais facilmente omitem.
5. **Privacidade física do produtor (`US-04.2`) e proteção de encomendas ativas (`US-12.3`):** Um produtor que escolhe «Ponto de encontro» não pode ter a morada exata da sua quinta exposta no anúncio público; e um anúncio `Ativo` com encomendas `Pendente` ou `Confirmada` não pode ser retirado sem tratamento prévio dessas encomendas (Invariante 1 do DDD do D2).

### 1.1 Análise de Risco — Tabela FMEA (*Failure Mode and Effects Analysis*)

Escala adotada: **S** (Severidade, 1–10), **O** (Ocorrência, 1–10), **D** (Dificuldade de Deteção, 1–10), **RPN** $= S \times O \times D$.

| ID | Modo de Falha (UC01) | Causa Potencial | Efeito no Sistema / *Stakeholder* | S | O | D | RPN | Controlo Formal Provado em Dafny (`src/WasteMeNot.dfy`) |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **FM-UC01-1** | Publicação de anúncio com quantidade nula ou negativa (`qtd <= 0`) | Campo vazio, erro de digitação de António ou falha de estimação de `UC02` (`US-02.2`, HE 0/1) | Compradores veem oferta fantasma; divisão/reserva de stock corrompida em `UC08` | 9 | 7 | 5 | **315** | Predicado `QuantidadeValida(q)` (`q > 0`), contrato de `ConfirmarOuCorrigirProdutoEQuantidade`, `AplicarSugestaoFoto` e invariante `[I4]`/`[I6]` de `Valid()`. |
| **FM-UC01-2** | Sincronização automática de anúncio *offline* já expirado | Produtor cria anúncio sem rede (`US-06.1`); rede só regressa após `disponivelAte` (`US-06.3`) | Exposição de alimento possivelmente estragado (risco de segurança alimentar, D1) | 9 | 6 | 7 | **378** | Invariante `[I4]` (`estado == Ativo ==> disponivelAte > relogioAtual`) + guarda em `SincronizarAnuncioOffline` (retorna `RascunhoExpirado`). |
| **FM-UC01-3** | Publicação de anúncio incompleto (falta produto, preço, local ou data limite) | Avanço prematuro no formulário multi-ecrã (D1 HE: *Reconhecimento* 0/1, *Prevenção de erros* 0/1) | Anúncio incoerente visível a compradores; impossibilidade de combinar recolha ou calcular preço | 8 | 7 | 5 | **280** | Campos `Option<...>` em `RascunhoAnuncio` + predicado `RascunhoCompletoEValido` obrigatório em `PublicarAnuncio` (caso contrário `RascunhoIncompleto`). |
| **FM-UC01-4** | Publicação com preço negativo ou confusão entre «preço omisso» e «oferta 0,00 €» | Erro de entrada (`US-03.3`) ou valor por omissão `0` em variáveis não inicializadas | Perda financeira do produtor (oferta involuntária a 0 €) ou preço negativo em `UC08`/`UC15` | 9 | 6 | 6 | **324** | `precoCentimos: Option<Centimos>` distingue `None` (não definido) de `Some(0)` (`EOfertaGratuita`); `PrecoValido(p)` (`p >= 0`) imposto em `DefinirPreco` e `[I4]`/`[I6]`. |
| **FM-UC01-5** | Exposição da morada exata da quinta quando o produtor escolheu «Ponto de encontro» | Uso indevido do campo `localQuinta` na publicação (`US-04.2`) | Violação da privacidade física do produtor e desconforto comunitário | 8 | 4 | 7 | **224** | Função pura `ResolverLocalRecolha(modo, localQuinta)` verificada na pós-condição de `PublicarAnuncio` e no invariante `[I4]`. |
| **FM-UC01-6** | Perda de dados já preenchidos quando a fotografia é desfocada (`UC02` falha) | Reinicialização do rascunho ao receber `SemSugestao` (`US-01.2`) | Frustração e abandono da aplicação por produtores com baixa literacia digital (`N6`, `N8`) | 6 | 7 | 4 | **168** | Pós-condição de frame em `AplicarSugestaoFoto`: quando `SemSugestao`, `ensures rascunhos == old(rascunhos)`. |
| **FM-UC01-7** | Retirada de anúncio com encomendas `Pendente` ou `Confirmada` | Produtor aciona «Retirar» sem verificar pedidos ativos (`US-12.3`, DDD Inv. 1) | Encomendas órfãs com pagamento retido e quebra de confiança comunitária | 9 | 5 | 6 | **270** | Predicado `TemEncomendasAtivas(aid)` em `RetirarAnuncio`: retorna `EncomendasAtivasExistentes` e mantém `anuncios == old(anuncios)`. |
| **FM-UC01-8** | Publicação sem sessão iniciada, por utilizador não-produtor, ou alteração de anúncios existentes | Falha de controlo de acesso (`UC14`) ou efeito lateral sobre o mapa `anuncios` (Garantia Mínima `UC01`) | Anúncios falsos/não autorizados ou corrupção silenciosa de anúncios de outros produtores | 8 | 4 | 6 | **192** | `ProdutorAutenticado(uid)` em todos os métodos + frame condition `forall k :: k in old(anuncios) ==> anuncios[k] == old(anuncios)[k]`. |

### 1.2 Análise STPA — Ações de Controlo Inseguras (*Unsafe Control Actions*, Leveson & Thomas, 2018)

**Perigos de sistema relevantes para UC01:**
- **H1 (Segurança alimentar):** Disponibilização pública de produto perecível cuja validade já expirou.
- **H2 (Integridade transacional):** Entrada no catálogo ativo de um anúncio incompleto ou com quantidade/preço inválidos, propagando erro para `UC08`, `UC15` e `UC10`.
- **H3 (Privacidade / Autorização):** Exposição da morada da quinta contra a vontade do produtor ou publicação por ator não autorizado.
- **H4 (Quebra de compromisso):** Retirada de um anúncio enquanto existem encomendas ativas (`Pendente`/`Confirmada`).

**Controlador:** *Gestor de Publicação de Anúncios (`WasteMeNot` — UC01)*.

| Ação de Controlo | Não fornecida (*Not providing*) | Fornecida causando perigo (*Providing causes hazard*) | Demasiado cedo / tarde / fora de ordem (*Timing / Order*) | Parada cedo demais / aplicada tempo demais (*Duration*) |
| :--- | :--- | :--- | :--- | :--- |
| **`PublicarAnuncio`** | **UCA-1:** Não guarda como `PorEnviar` quando não há rede (`US-06.1`), levando à perda do registo do excedente na horta e ao desperdício alimentar. | **UCA-2:** Publica anúncio `Ativo` com rascunho incompleto, `qtd <= 0`, `preco < 0`, sem sessão (`UC14`) ou expondo `localQuinta` em modo `PontoEncontro` (**H2, H3**). | **UCA-3:** Publica como `Ativo` antes de validar todos os campos obrigatórios ou com `disponivelAte <= relogioAtual` (**H1, H2**). | *N/A* (ação discreta atómica). |
| **`SincronizarAnuncioOffline`** | **UCA-4:** Nunca sincroniza anúncio `PorEnviar` válido quando a rede regressa (`US-06.2`), deixando o excedente estragar-se sem compradores. | **UCA-5:** Transita `PorEnviar` para `Ativo` sem verificar o relógio atual (**H1**). | **UCA-6:** Sincroniza **demasiado tarde** (após `disponivelAte <= relogioAtual`) sem bloquear e pedir decisão ao produtor (`US-06.3`, **H1**). | *N/A* (transição discreta). |
| **`AvancarRelogioEExpirar`** | **UCA-7:** Não expira anúncios `Ativo` quando `relogioAtual >= disponivelAte`, mantendo produto vencido visível aos compradores (**H1**). | **UCA-8:** Expira anúncios cujo `disponivelAte > relogioAtual` ou altera anúncios `PorEnviar`/`Retirado` (**H2**). | **UCA-9:** Expira tarde demais (depois de permitir nova encomenda sobre anúncio vencido, **H1**). | **UCA-10:** Ciclo de expiração termina antes de percorrer todos os anúncios (`i < |ordemAnuncios|`), deixando anúncios vencidos ativos (**H1**). |
| **`RetirarAnuncio`** | **UCA-11:** Impede o produtor de retirar anúncio sem encomendas quando já não tem fruta (`US-12.2`), gerando pedidos impossíveis de satisfazer (**H2**). | **UCA-12:** Retira anúncio `Ativo` enquanto existem encomendas `Pendente` ou `Confirmada` (`US-12.3`, **H4**). | **UCA-13:** Retira anúncio antes do tratamento das encomendas pendentes (**H4**). | *N/A* (transição discreta). |

### 1.3 Preparação para Revisão Adversa entre Pares (Secção 1.3 / Item 6 do D3)

- **Contra-argumento mais forte expectável de outro grupo:** *«UC01 (Criar anúncio) é apenas a inserção de um registo num catálogo. Com base na vossa própria evidência do D2, não teria sido mais crítico formalizar `UC08` (Encomendar e retenção de pagamento) em vez de `UC01`?»*
- **Resposta fundamentada em evidência D1/D2:**
  1. *Concessão parcial honesta:* O fluxo financeiro de `UC08` (retenção e devolução do pagamento) é efetivamente de risco elevado e está previsto na arquitetura do sistema; contudo, no modelo de domínio final do D2 (Figura 4), os três *Core Domains* do *Waste me Not* são **BC1 (Banca de Mercado / Anúncios)**, **BC2 (Negociação de Preço)** e **BC3 (Avaliações e Confiança)**, enquanto **BC4 (Encomendas)** é *Supporting Domain* porque reutiliza os invariantes produzidos por BC1 e BC2.
  2. *Evidência empírica direta do D1:* Na Avaliação Heurística de Nielsen do D1, «Criar anúncio» foi a área de foco **mais frágil do sistema (4/10 vs. 6/10 de Encomendar)**, com falha simultânea em *Prevenção de erros* e *Recuperação de erros*, usada pelo utilizador mais vulnerável (*António*, baixa literacia digital e sem rede na horta).
  3. *Criticidade de segurança alimentar e de raiz:* Ao contrário de um catálogo comercial estático, cada anúncio do *Waste me Not* é perecível e pode nascer *offline* (`PorEnviar`). Provar em Dafny que **nenhum anúncio incompleto, sem validade futura, com stock/preço inválido ou expirado entra no estado `Ativo`** — e que o modelo base já impõe a conservação de stock (`0 <= qtdDisponivelKg <= quantidadeInicialKg`) e proteção contra retirada com encomendas ativas (`US-12.3`) — protege simultaneamente a segurança alimentar e a base sobre a qual `UC15` (João) e `UC10` (Simão) operam.

---

## 2. Arquitetura da Especificação Formal em Dafny (`src/WasteMeNot.dfy`)

Seguindo integralmente o *Tutorial 3 (From BDD to Dafny v1.1)* e as aulas de *Program Specification and Verification* (Dafny 4.x):

- **Modelo centralizado único (`class WasteMeNot`):** encapsula todo o estado do sistema (`relogioAtual`, `utilizadores`, `sessoesAtivas`, `anuncios`, `ordemAnuncios`, `rascunhos`, `encomendas`, `avaliacoes`, `negociacoes`), com os tipos e invariantes base já preparados para a integração de UC10 (Simão) e UC15 (João).
- **Invariante de classe (`ghost predicate Valid()`):** composto por 9 conjunções comentadas (`[I1]` a `[I9]`), assumido (`requires Valid()`) e restabelecido (`ensures Valid()`) em todos os métodos.
- **Predicados executáveis partilhados entre especificação e implementação:** `ProdutoValido`, `QuantidadeValida`, `PrecoValido`, `EOfertaGratuita`, `DataLimiteValida`, `ModoRecolhaValido`, `TaxaEntregaValida`, `RascunhoCompletoEValido`, `AnuncioVisivelACompradores`, `EncomendaAtiva`, `ProdutorAutenticado`, `TemEncomendasAtivas`, `NotaEstrelasValida`, `ParticipouNaEncomenda` e `NegociacaoAberta`. Sendo compiláveis (não-`ghost`), impedem divergência entre contratos e código executável.
- **Condições de fronteira (*frame conditions*):** todos os métodos com `modifies this` especificam explicitamente o que permanece inalterado (ex.: `ensures forall k :: k in old(anuncios) ==> k in anuncios && anuncios[k] == old(anuncios)[k]`, provando formalmente a *Garantia Mínima* do caso de uso `UC01`).
- **Verificação de ciclos `while` com invariantes e terminação (`decreases`):** implementada nos métodos `AvancarRelogioEExpirar(horas)` (transita atomicamente todos os anúncios `Ativo` vencidos para `Expirado`, restabelecendo `[I4]`) e `ListarAnunciosVisiveis()` (retorna exatamente todos os anúncios visíveis a compradores).
- **Interação entre cenários e ordem de passos `When`:**
  - *Independência de ordem:* os passos `ConfirmarOuCorrigirProdutoEQuantidade`, `DefinirPreco` e `DefinirRecolhaEValidade` atuam sobre campos disjuntos de `RascunhoAnuncio`; o cenário executável `Test_Cenario10_OrdemAlternativaPassosWhen` verifica formalmente a ordem inversa (`Recolha -> Preço -> Produto/Qtd -> Publicar`).
  - *Resolução de conflitos:* (1) `US-06` (*offline*) vs `US-13.4` (expiração) resolvido por `[I4]` + `SincronizarAnuncioOffline` (`RascunhoExpirado`); (2) `UC01` (publicar) vs `US-12.3` (retirar com encomendas ativas) resolvido por `TemEncomendasAtivas` em `RetirarAnuncio`; (3) `US-01.2` (foto desfocada) vs preenchimento em curso resolvido pela preservação do rascunho em `AplicarSugestaoFoto`.

### 2.1 Evidência de Verificação e Execução (Dafny 4.11.0 + Z3 4.12.1)

O ficheiro [`src/WasteMeNot.dfy`](../src/WasteMeNot.dfy) foi verificado estaticamente com **Dafny 4.11.0** e **Z3 4.12.1** sem erros nem avisos, e traduzido para Python executável (conforme o Passo 4 do *Tutorial 3*) para confirmar a execução integral de `Main()`. Na versão inicial só com o UC01, o verificador registou `50 verified, 0 errors`; após a integração de UC10 e UC15 no ramo `main`, o ficheiro final verifica integralmente com `108 verified, 0 errors` e executa os 33 cenários BDD:

```text
$ dafny verify src/WasteMeNot.dfy
Dafny program verifier finished with 108 verified, 0 errors

$ dafny run src/WasteMeNot.dfy
Waste me Not (UC01 -> UC15 -> UC10): cenario integrado executado e verificado!
Waste me Not (UC15 Negociar preco): todos os cenarios BDD executados e verificados!
Waste me Not (UC10 Avaliar): todos os cenarios BDD de UC10 executados e verificados!
Waste me Not (UC01 Criar Anuncio): todos os 14 cenarios BDD executados e verificados com sucesso!
```

**Falhas de verificação detetadas pelo provador como *feedback* de especificação (Semana 12):**
Durante o desenvolvimento da prova inicial do UC01, o verificador Dafny identificou quatro lacunas subtis de especificação antes de atingir `50 verified, 0 errors`:
1. **Ordem de boa-formação em pós-condições (`DescartarAnuncioOffline` e `RetirarAnuncio`):** o acesso `anuncios[anuncioId]` surgia antes de `anuncioId in anuncios`, exigindo guarda explícita de domínio antes da indexação do mapa.
2. **Enquadramento (*framing*) de ciclo `while` sob `modifies this` (`AvancarRelogioEExpirar`):** o provador assinalou que, sem invariantes de fronteira explícitos no ciclo (ex.: `invariant utilizadores == old(utilizadores)`), um ciclo num método com `modifies this` pode arbitrariamente alterar qualquer campo de `this`.
3. **Contratos parciais de atualização de mapa e testemunha existencial:** `RegistarUtilizador`, `CriarEncomendaPendente` e os passos do rascunho precisaram de pós-condições exatas de atualização de mapa (`m == old(m)[k := v]`) e de uma testemunha `assert` explícita para o quantificador existencial de `TemEncomendasAtivas`.
4. **Explosão de *E-matching* num cenário excessivamente longo:** um teste único com 15 chamadas mutáveis consecutivas excedeu o limite de tempo do Z3 (31 s); dividi-lo nos dois critérios distintos do D2 (`US-12.3` e `US-12.2` + Garantia Mínima) eliminou o *timeout* e verificou todos os alvos em ~20 s.

### 2.2 Resumo dos 14 Cenários Executáveis com `assert`

| Método de Teste em `src/WasteMeNot.dfy` | Tipo | Cenário BDD / Regra Verificada |
| :--- | :--- | :--- |
| `Test_Cenario1_FluxoPrincipal_PublicarComFotografia` | Positivo | Fluxo principal BDD (`UC01` + `UC02`, `US-01.1`, `US-03.1`, `US-04.1`): foto sugerida `"laranjas"` 12 kg, `1,20 €/kg`, Quinta, até amanhã → `Ativo` e visível. |
| `Test_Cenario2_Alternativo_CorrigirProdutoSugerido` | Alternativo | Fluxo alternativo BDD (`US-02.1`): `UC02` sugere `"limões"`, produtor corrige para `"laranjas"` e 12 kg mantendo `temFoto == true`. |
| `Test_Cenario3_Excecao_FotografiaSemUtilidade` | Exceção + Recuperação | Exceção BDD (`US-01.2` / Extensão `1a`): `SemSugestao` falha com `FotografiaSemUtilidade`, preserva preço/recolha já preenchidos e permite introdução manual. |
| `Test_Cenario4_Excecao_QuantidadeInvalida` | Negativo / Exceção | Exceção BDD (`US-02.2`): quantidade `0` e `-3` rejeitadas com `QuantidadeInvalida`; tentativa de publicar bloqueada (`RascunhoIncompleto`), 0 anúncios criados. |
| `Test_Cenario5_Excecao_PrecoInvalido` | Negativo / Exceção | Exceção BDD (`US-03.3`): preço `-50` cêntimos rejeitado com `PrecoInvalido`; publicação bloqueada sem alterar estado. |
| `Test_Cenario6_Alternativo_OferecerProdutoGratuito` | Alternativo / Fronteira | Fluxo alternativo BDD (`US-03.2`): preço `0,00 €` (`0` cêntimos) aceite, `EOfertaGratuita(precoCentimos) == true` e visível. |
| `Test_Cenario7_Excecao_PublicarSemRedeESincronizar` | Exceção + Sincronização | Exceção BDD (`US-06.1`, `US-06.2`): sem rede guarda `PorEnviar` (invisível); ao voltar rede dentro da validade, sincroniza para `Ativo` (visível). |
| `Test_Cenario8_Conflito_OfflineExpiradoDescartado` | Conflito / Negativo | Conflito `US-06.3` vs `US-13.4`: relógio ultrapassa `disponivelAte`; sincronização bloqueada (`RascunhoExpirado`), produtor descarta (`Retirado`). |
| `Test_Cenario9_PontoDeEncontroEEntregaComTaxa` | Positivo + Negativos | `US-04.2` e `US-04.3`: rejeita local vazio e taxa negativa; valida `PontoEncontro("Largo da Igreja")` sem expor `localQuinta` + entrega `3,00 €`. |
| `Test_Cenario10_OrdemAlternativaPassosWhen` | Ordem Alternativa | Tutorial 3 Req. 3: executa `Recolha -> Preço -> Produto/Qtd -> Publicar` e prova resultado equivalente à ordem canónica. |
| `Test_Cenario11a_Conflito_RetirarAnuncioComEncomendaAtiva` | Conflito / Negativo | `US-12.3` (conflito com encomenda `Pendente`): tentativa de retirar anúncio com encomenda ativa é bloqueada (`EncomendasAtivasExistentes`) e mantém estado `Ativo`. |
| `Test_Cenario11b_RetirarAnuncioSemEncomendas_E_GarantiaMinima` | Positivo + Frame | `US-12.2` e Garantia Mínima `UC01`: publicar 2.º anúncio preserva intacto o 1.º; retirar anúncio sem encomendas transita-o para `Retirado` (invisível). |
| `Test_Cenario12_Negativos_SessaoPapelEExpiracao` | Negativos + Ciclo | `UC14` + `US-13.4`: rejeita produtor sem sessão (`SessaoNaoIniciada`), comprador (`UtilizadorNaoProdutor`) e data limite `<= relogioAtual`; avança relógio e prova transição automática para `Expirado`. |
| `Test_Cenario13_Seguranca_AutorizacaoProdutoVazioESessao` | Negativos / Autorização | `UC01` + `UC14` + `US-12`: rejeita produto vazio (`ProdutoInvalido`), impede outro produtor de retirar anúncio alheio (`NaoEProprietario`) e verifica bloqueio imediato após `TerminarSessao`. |

---

## 3. Rastreabilidade Inversa e Ponta-a-Ponta

### 3.1 Nota de Rastreabilidade Inversa (Cláusula Formal Dafny → Linguagem Natural → BDD / UC / US / D1)

A tabela seguinte traduz **cada cláusula formal** de `src/WasteMeNot.dfy` de volta para o requisito em linguagem natural que codifica (verificação de rastreabilidade inversa exigida no Item 4 do D3), ligando-a à cadeia completa de artefactos do D2 e do D1.

| Elemento / Cláusula Formal em Dafny | Tradução em Linguagem Natural (Requisito Codificado) | Passo BDD / Caso de Uso (D2) | História / Invariante DDD (D2) | Evidência de Terreno (D1) |
| :--- | :--- | :--- | :--- | :--- |
| `Valid()` `[I3]` & `ProdutorAutenticado(uid)` (`uid in sessoesAtivas && estadoConta == Ativa && papel == Produtor`) | Apenas um produtor registado, com conta ativa e sessão iniciada, pode criar, configurar, publicar, sincronizar ou retirar anúncios. | Contexto BDD: *«Dado que o António tem sessão iniciada»*; Pré-condição `UC01` (`UC14`). | `US-24`, `US-25`; BC8 `ContaUtilizador`. | Decisão do grupo no D2; nota `N8` (acesso simples). |
| `ProdutoValido(p)` (`|p| > 0`) & `Valid()` `[I4]`/`[I6]` | Todo o anúncio tem de identificar explicitamente um produto (nome não vazio), quer por reconhecimento fotográfico quer por inserção manual. | Passo 2 `UC01`; Cenários 1, 2 e 3 BDD. | `US-01.1`, `US-01.2`, `US-02.1`; BC1 `Anuncio.produto`. | `FM.1/AM.12`, `FM.4`, `AM.13`, `PM.27`; UED Produtor (Área 2). |
| `QuantidadeValida(q)` (`q > 0`) & `ensures !QuantidadeValida(q) ==> !ok && erro == QuantidadeInvalida && rascunhos == old(rascunhos)` | A quantidade anunciada tem de ser estritamente superior a zero; se for vazia, zero ou negativa, o sistema recusa avançar e não altera o estado. | Cenário 4 BDD (*Exceção - quantidade inválida*). | `US-02.2`; BC1 `QuantidadeVO (valor > 0)`. | UED Produtor (Área 2); D1 HE *Prevenção de erros* (0/1). |
| `Valid()` `[I4]`: `0 <= a.qtdDisponivelKg <= a.quantidadeInicialKg` | A quantidade disponível de um anúncio nunca pode ser negativa nem exceder a quantidade inicial anunciada (conservação de stock). | `UC01` + `UC08` (reserva em `CriarEncomendaPendente`). | DDD Invariante 1 (*Conservação de quantidade*, D2 p. 23). | `FM.3`, UED Comprador (Área 3). |
| `PrecoValido(p)` (`p >= 0`) & `ensures !PrecoValido(p) ==> !ok && erro == PrecoInvalido` | O preço unitário é definido livremente pelo produtor, mas nunca pode ser negativo; valores negativos são rejeitados sem alterar o rascunho. | Cenário 5 BDD (*Exceção - preço inválido*). | `US-03.1`, `US-03.3`; DDD Invariante 2 (`precoUnitario >= 0`). | `CM.37` (tensão no preço); nota `N7` (liberdade de preço). |
| `EOfertaGratuita(p)` (`p == 0`) & `precoCentimos: Option<Centimos>` (`Some(0)` vs `None`) | Quando o produtor indica `0,00 €`, o anúncio é válido e classificado como oferta gratuita (sem pagamento), distinguindo-se rigorosamente de um preço ainda por preencher. | Cenário 6 BDD (*Fluxo alternativo - oferecer o produto*). | `US-03.2`; BC1 `PrecoVO (0€ = oferta)`. | `CM.37`; nota `N7` (doações e preços simbólicos). |
| `ResolverLocalRecolha(PontoEncontro(l), q) == l` & `ModoRecolhaValido` & `TaxaEntregaValida` | O produtor escolhe recolha na quinta ou num ponto de encontro (neste caso, o anúncio mostra esse ponto e nunca a morada exata da quinta) e pode ativar entrega opcional com taxa não negativa. | Cenário 1 BDD (*escolhe "Na minha quinta"*); Passo 2 `UC01`. | `US-04.1`, `US-04.2`, `US-04.3`; BC1 `LocalRecolhaVO`. | `FM.3/AM.25`, `AM.22`, `PM.31`, `PM.32`; notas `N1`, `N2`, `N4`. |
| `DataLimiteValida(ate, agora)` (`ate > agora`) & `Valid()` `[I4]`: `a.estado == Ativo ==> a.disponivelAte > relogioAtual` | Todo o anúncio publicado tem data limite posterior ao instante de submissão, e nenhum anúncio no estado `Ativo` permanece disponível após expirar. | Cenário 1 BDD (*"Disponível até amanhã"*); `UC01` Passo 2. | `US-04.1`, `US-13.4`; DDD Invariante 2 (*Validade e preço*). | `FM.4`, `AM.13`, `PM.27`; Visão D1 («banca só tem fruta enquanto fresca»). |
| `AplicarSugestaoFoto` (`SemSugestao ==> !ok && erro == FotografiaSemUtilidade && rascunhos == old(rascunhos)`) | Se a fotografia estiver desfocada e `UC02` não identificar o produto, a aplicação recusa prosseguir automaticamente mas preserva integralmente tudo o que o produtor já tinha preenchido, permitindo correção ou entrada manual. | Cenário 3 BDD (*Exceção - fotografia sem utilidade*); Extensão `1a` de `UC01`. | `US-01.2`. | Brief (reconhecimento por foto); D1 HE *Recuperação de erros* (0/1). |
| `ConfirmarOuCorrigirProdutoEQuantidade` (preserva `temFoto`, `precoCentimos`, `modoRecolha`, `disponivelAte`) | O produtor pode corrigir o produto e a quantidade sugeridos pela aplicação sem perder a fotografia nem os restantes campos já configurados. | Cenário 2 BDD (*Fluxo alternativo - corrigir o produto sugerido*). | `US-02.1`. | UED Produtor (Área 2); wireframe «Confirmar produto e quantidade» (D1 Fig. 10). |
| `PublicarAnuncio` (`!RascunhoCompletoEValido ==> !ok && anuncios == old(anuncios)`) | Um anúncio só pode ser criado se todos os campos obrigatórios estiverem preenchidos e válidos; enquanto não estiver completo, nenhum anúncio é criado. | Garantia Mínima `UC01` (Cockburn, D2 p. 14). | `US-01`–`US-04`. | D1 HE *Prevenção de erros* (0/1) e *Reconhecimento em vez de memorização* (0/1). |
| `PublicarAnuncio` (`temRede ==> estado == Ativo && AnuncioVisivelACompradores(...)`) + copia exata dos campos | Quando há rede e os dados são válidos, é criado um anúncio no estado `Ativo`, visível aos compradores próximos, com exatamente os dados submetidos. | Cenário 1 BDD; Garantia de Sucesso `UC01` (D2 p. 15). | `US-01.1`. | `FM.1/AM.12`, `FM.4`, `PM.27`; nota `N6`. |
| Frame condition em `PublicarAnuncio`: `forall k :: k in old(anuncios) ==> k in anuncios && anuncios[k] == old(anuncios)[k]` | A criação de um novo anúncio nunca modifica nem apaga anúncios previamente existentes no sistema. | Garantia Mínima `UC01` (*«Os anúncios existentes não são alterados por este caso de uso»*, D2 p. 14). | Integridade do catálogo BC1. | Proteção contra perda acidental de ofertas ativas (Persona António). |
| `PublicarAnuncio` (`!temRede ==> estado == PorEnviar && !AnuncioVisivelACompradores(...)`) | Sem cobertura móvel na horta, carregar em «Publicar» guarda o anúncio localmente como `PorEnviar`, mantendo-o invisível aos compradores até haver rede. | Cenário 7 BDD (*Exceção - publicar sem rede*). | `US-06.1`; BC7 `RegistoColheita.PorEnviar`. | `AM.24`, `PM.29` (produtor sem rede na horta); Persona António. |
| `SincronizarAnuncioOffline` (sucesso se `disponivelAte > relogioAtual`, erro `RascunhoExpirado` caso contrário) & `DescartarAnuncioOffline` | Quando a rede regressa, um anúncio `PorEnviar` ainda dentro da validade é publicado (`Ativo`); se já expirou, a publicação automática é bloqueada para que o produtor o descarte ou atualize. | Extensão operacional do Cenário 7 BDD. | `US-06.2`, `US-06.3`. | `AM.24`, `PM.29`, `AM.13` (fruta estraga-se). |
| `RetirarAnuncio` (`old(TemEncomendasAtivas(aid)) ==> !ok && erro == EncomendasAtivasExistentes && anuncios == old(anuncios)`) | Um anúncio publicado só pode ser retirado se não tiver encomendas pendentes ou confirmadas; caso existam, o sistema bloqueia a retirada. | Conflito entre `UC01`/`UC03` e `UC08`. | `US-12.2`, `US-12.3`; DDD Invariante 1 (D2 pp. 23–24). | Proteção de transações comunitárias; D1 HE *Prevenção de erros*. |
| `AvancarRelogioEExpirar` (ciclo `while` + `invariant` + `decreases`) & `ListarAnunciosVisiveis` | Ao passar a data limite, todos os anúncios `Ativo` vencidos transitam para `Expirado` e deixam de aparecer na lista visível aos compradores. | Conflito temporal com `UC01` e `UC05`. | `US-13.4`; DDD Invariante 2. | `FM.4`, `AM.13`, `PM.27`; Visão D1 (frescura). |
| `Valid()` `[I2]`, `[I7]`, `[I8]`, `[I9]` (modelo base partilhado) | Estabelece na classe central os invariantes de base para `Encomenda`, `Avaliacao` (nota `1..5`, só após `Entregue`, média coerente — `UC10`) e `Negociacao` (preço `>= 0`, no máximo 1 proposta aberta por anúncio/comprador — `UC15`). | Base partilhada para `UC10` (Simão) e `UC15` (João). | `US-19`, `US-28`; BC2, BC3, BC4. | `AM.26`, `SM.9`, `CM.37`, notas `N7`, `N9`, `N11`. |

### 3.2 Exemplos de Cadeia de Rastreabilidade Ponta-a-Ponta (Semana 13)

1. **Requisito «Oferta gratuita e proteção contra preço negativo»:**
   - **D1 (Dados contextuais):** Modelo Cultural `CM.37` (*«O produtor faz um produto caseiro... o consumidor quer preços justos e negociáveis»*) + Nota de Afinidade `N7` (*«preferem valores simbólicos, doações ou preços negociáveis»*) + Avaliação Heurística do fluxo Criar Anúncio (*Prevenção de erros: 0/1*, *Recuperação de erros: 0/1*).
   - **D2 (História & Caso de Uso):** `US-03` (*Definir o preço do anúncio*, critérios `US-03.2` Oferecer `0,00 €` e `US-03.3` Preço inválido) → `UC01` Passo 2 (Cockburn) → DDD Invariante 2 (`precoUnitario >= 0`).
   - **D2 (BDD):** Cenário 5 (*Exceção - preço inválido*) e Cenário 6 (*Fluxo alternativo - oferecer o produto*).
   - **D3 (Dafny verificado):** `PrecoValido(p)` (`p >= 0`), `EOfertaGratuita(p)` (`p == 0`), `RascunhoAnuncio.precoCentimos: Option<Centimos>`, contratos de `DefinirPreco` e `PublicarAnuncio`, verificados estaticamente em `Test_Cenario5_Excecao_PrecoInvalido` e `Test_Cenario6_Alternativo_OferecerProdutoGratuito`.

2. **Requisito «Preparar anúncio sem rede na horta com proteção de frescura»:**
   - **D1 (Dados contextuais):** Modelos de Artefactos e Físico `AM.24`, `PM.29` (*«O produtor pode não ter rede onde trabalha»*) + `AM.13` (*«O que sobra no fim do dia estraga-se»*) + Persona *António* (*deal-breaker: «depender de internet que não tem»*).
   - **D2 (História & Caso de Uso):** `US-06` (*Preparar o anúncio sem rede*, critérios `US-06.1` Guardar sem rede, `US-06.2` Enviar com rede, `US-06.3` Expirado) → DDD BC7 `RegistoColheita (PorEnviar, Publicado)`.
   - **D2 (BDD):** Cenário 7 (*Exceção - publicar sem rede*).
   - **D3 (Dafny verificado):** `EstadoAnuncio.PorEnviar`, invariante `[I4]` (`estado == Ativo ==> disponivelAte > relogioAtual`), contratos de `PublicarAnuncio(uid, false)`, `SincronizarAnuncioOffline` (erro `RascunhoExpirado`) e `DescartarAnuncioOffline`, verificados em `Test_Cenario7_Excecao_PublicarSemRedeESincronizar` e `Test_Cenario8_Conflito_OfflineExpiradoDescartado`.

---

## 4. Pressupostos, Ambiguidades e Omissões Deliberadas (Tutorial 3, Requisito 7)

### (a) Pressupostos assumidos na formalização
1. **Representação monetária em cêntimos inteiros (`type Centimos = int`):** `1,20 €` corresponde a `120` e `0,00 €` a `0`. Evita erros de arredondamento de vírgula flutuante e mantém a aritmética linear decidível no provador Z3.
2. **Tempo lógico discreto em horas (`type Timestamp = int`):** «Disponível até amanhã» é modelado como `relogioAtual + 24`.
3. **Quantidades discretas positivas (`int > 0`):** alinhadas com os exemplos do D2 (`12 kg`, `3 kg`); para quantidades fracionárias (ex.: gramas), o mesmo modelo aplica-se bastando interpretar a unidade em gramas.
4. **Um rascunho em curso por produtor:** `rascunhos: map<UtilizadorId, RascunhoAnuncio>` modela a sessão ativa de preenchimento do formulário `UC01` de cada produtor.

### (b) Aspetos deixados ambíguos nos cenários BDD do D2
1. **Obrigatoriedade da fotografia após falha de `UC02` (`US-01.2` / Extensão `1a`):** o D2 afirma que o sistema «pede outra fotografia ou deixa-o indicar o produto à mão». O modelo regista `temFoto: bool` e permite publicação manual após `SemSugestao`, desde que todos os campos obrigatórios de negócio estejam preenchidos.
2. **Publicação de anúncio *offline* já expirado (`US-06.3`):** o critério de aceitação diz que a aplicação «pergunta se quer publicar na mesma ou descartá-lo». Por coerência com o invariante de frescura `[I4]` (`Ativo ==> disponivelAte > relogioAtual`), o modelo recusa a publicação automática expirada (`RascunhoExpirado`), exigindo descarte explícito (`DescartarAnuncioOffline`) ou nova data limite válida.
3. **Unidade da quantidade (`kg` vs. `un.`) e categoria estética:** presentes no glossário/DDD, mas omitidas nos cenários BDD de `UC01`, que usam exclusivamente quilogramas.

### (c) O que o modelo omite deliberadamente
1. **Requisitos não-funcionais de tempo real e usabilidade:** o critério `US-01.3` (*«publicado em menos de um minuto»*) é um atributo de qualidade de interface/desempenho (tratado na Semana 14 com cenários de Bass), fora do âmbito de correção funcional em Dafny.
2. **Processamento real de imagem (`UC02`) e localização geográfica/GPS:** abstraídos respetivamente por `datatype SugestaoFoto` (equivalente à Camada Anti-Corrupção do DDD) e pelo predicado observável `AnuncioVisivelACompradores`.
3. **Métodos operacionais de `UC10` (Simão) e `UC15` (João):** os tipos, campos de estado e invariantes base (`[I2]`, `[I7]`, `[I8]`, `[I9]`) do modelo partilhado serviram de base à integração completa de UC10 e UC15 na versão final de `src/WasteMeNot.dfy`.
