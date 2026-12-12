// ============================================================================
// Waste me Not — Entregavel 3 (Especificacao Formal em Dafny 4.x)
// ============================================================================
// Autor desta fase: Daniel Ribeiro (uc2023208712@student.uc.pt)
// Responsabilidade: Modelo base partilhado (tipos, predicados e classe central)
//                   + Especificacao, implementacao, verificacao e testes de
//                     UC01 (Criar anuncio).
// Extensoes no mesmo modelo centralizado:
//   - UC10 (Avaliacao de pessoas) -> Simao Carvalho
//   - UC15 (Negociar preco)       -> Joao Neto
//
// ----------------------------------------------------------------------------
// TEXTO INTEGRAL DOS CENARIOS BDD (Entregavel 2, Seccao 4 — UC01 Criar anuncio)
// ----------------------------------------------------------------------------
// # language: pt
// # UC01 Criar anuncio (inclui UC02 Obter sugestao por fotografia). Ator: Produtor.
// # A partir das historias US-01 a US-04, US-06 e US-12 (modelo de dominio BC1/BC7).
//
// Funcionalidade: Criar anuncio
//   Como produtor
//   Quero tornar disponivel uma quantidade de produto tirando uma fotografia
//   Para o vender antes de se estragar sem perder o dia na banca
//
//   Contexto:
//     Dado que o Antonio tem sessao iniciada na aplicacao
//
//   Cenario 1: Fluxo principal - publicar um anuncio com fotografia
//     Dado que o Antonio tirou uma fotografia a fruta
//     E que a aplicacao sugeriu "laranjas" e "12 kg"
//     Quando confirma o produto e a quantidade
//     E define o preco de "1,20 EUR por kg"
//     E escolhe "Na minha quinta" e "Disponivel ate amanha"
//     E carrega em "Publicar"
//     Entao o anuncio fica visivel aos compradores proximos
//     E o Antonio ve a confirmacao "Anuncio publicado"
//
//   Cenario 2: Fluxo alternativo - corrigir o produto sugerido (US-02)
//     Dado que a aplicacao sugeriu "limoes" mas a fruta sao laranjas
//     Quando o Antonio altera o produto para "laranjas" e a quantidade para "12 kg"
//     Entao o anuncio passa a mostrar "laranjas" e "12 kg"
//
//   Cenario 3: Excecao - fotografia sem utilidade (US-01 / Extensao 1a UC01)
//     Dado que a fotografia esta desfocada e a aplicacao nao identifica o produto
//     Quando o Antonio tenta continuar
//     Entao a aplicacao pede outra fotografia ou deixa-o indicar o produto a mao
//     E mantem o que ele ja tinha preenchido
//
//   Cenario 4: Excecao - quantidade invalida (US-02)
//     Dado que o Antonio deixou a quantidade vazia (ou <= 0)
//     Quando tenta continuar
//     Entao a aplicacao pede uma quantidade maior que zero
//     E nao avanca para o passo seguinte
//
//   Cenario 5: Excecao - preco invalido (US-03)
//     Dado que o Antonio escreveu um preco negativo
//     Quando tenta continuar
//     Entao a aplicacao diz que o preco tem de ser um numero igual ou superior a zero
//
//   Cenario 6: Fluxo alternativo - oferecer o produto (US-03)
//     Dado que o Antonio prefere dar a fruta
//     Quando indica o preco "0,00 EUR"
//     Entao o anuncio aparece como oferta
//     E nao pede pagamento ao comprador
//
//   Cenario 7: Excecao - publicar sem rede (US-06)
//     Dado que o Antonio preencheu o anuncio e o telemovel nao tem rede
//     Quando carrega em "Publicar"
//     Entao a aplicacao guarda o anuncio como "por enviar"
//     E avisa que sera publicado quando houver rede
//
//   Cenarios adicionais cobertos (US-04, US-06.2/3, US-12, US-13.4, Req. 3 & 5):
//     - Ponto de encontro sem expor morada da quinta (US-04.2)
//     - Entrega opcional com taxa de transporte valida/invalida (US-04.3)
//     - Ordem alternativa dos passos When (preco/recolha antes do produto)
//     - Sincronizacao offline com rede (US-06.2) e conflito com expiracao (US-06.3)
//     - Conflito: retirar anuncio com/sem encomendas ativas (US-12.2 / US-12.3)
//     - Expiracao de anuncios vencidos ao avancar o relogio (US-13.4 / DDD Inv. 2)
//     - Rejeicao por falta de sessao (UC14), papel invalido ou data limite expirada
//
// ----------------------------------------------------------------------------
// TABELA DE MAPEAMENTO BDD -> DAFNY (Given / When / Then -> Elemento Dafny)
// ----------------------------------------------------------------------------
// | Passo BDD (UC01)                             | Elemento Dafny que o realiza                                              |
// |----------------------------------------------|---------------------------------------------------------------------------|
// | Dado: Antonio tem sessao iniciada (UC14)     | ProdutorAutenticado(produtorId), sessoesAtivas, IniciarSessao()           |
// | Dado: tirou fotografia / sugestao UC02       | AplicarSugestaoFoto(produtorId, Sugestao(p, q))                           |
// | Dado: fotografia desfocada (sem sugestao)    | AplicarSugestaoFoto(produtorId, SemSugestao)                              |
// | Quando: confirma produto e quantidade        | ConfirmarOuCorrigirProdutoEQuantidade(produtorId, prod, qtd)              |
// | Quando: altera produto/quantidade (US-02)    | ConfirmarOuCorrigirProdutoEQuantidade(produtorId, "laranjas", 12)         |
// | Quando: indica produto/qtd a mao (US-01.2)   | ConfirmarOuCorrigirProdutoEQuantidade(produtorId, prod, qtd)              |
// | Quando: define preco 1,20 EUR / 0,00 EUR     | DefinirPreco(produtorId, 120) / DefinirPreco(produtorId, 0)               |
// | Quando: escreve preco negativo               | DefinirPreco(produtorId, -10) -> ErroAnuncio.PrecoInvalido                |
// | Quando: escolhe Quinta / Ponto / Entrega     | DefinirRecolhaEValidade(produtorId, modo, permiteEnt, taxa, ate)          |
// | Quando: carrega em "Publicar" (com rede)     | PublicarAnuncio(produtorId, true)                                         |
// | Quando: carrega em "Publicar" (sem rede)     | PublicarAnuncio(produtorId, false) -> estado == PorEnviar                 |
// | Quando: telemovel volta a ter rede (US-06.2) | SincronizarAnuncioOffline(produtorId, anuncioId)                          |
// | Quando: produtor retira anuncio (US-12)      | RetirarAnuncio(produtorId, anuncioId)                                     |
// | Quando: passa a data limite (US-13.4)        | AvancarRelogioEExpirar(horas)                                             |
// | Entao: anuncio visivel aos compradores       | ensures AnuncioVisivelACompradores(anuncios[id], relogioAtual)            |
// | Entao: ve confirmacao "Anuncio publicado"    | ensures ok && erro == SemErro && anuncioId == Some(id) && estado == Ativo |
// | Entao: oferta (0 EUR) / sem pagamento        | ensures EOfertaGratuita(anuncios[id].precoCentimos)                       |
// | Entao: mantem o que ja tinha preenchido      | ensures rascunhos == old(rascunhos) (quando SemSugestao)                  |
// | Entao: pede qtd > 0 e nao avanca             | ensures !ok && erro == QuantidadeInvalida && estado inalterado            |
// | Entao: preco >= 0                            | ensures !ok && erro == PrecoInvalido && estado inalterado                 |
// | Entao: guardado "por enviar" + aviso rede    | ensures ok && erro == SemErro && estado == PorEnviar && !visivel          |
// | Entao: outros anuncios nao alterados (UC01)  | ensures forall k :: k in old(anuncios) ==> anuncios[k] == old(anuncios)[k]|
//
// ----------------------------------------------------------------------------
// TEXTO INTEGRAL DOS CENARIOS BDD (Entregavel 2, Seccao 4 — UC10 Avaliar)
// ----------------------------------------------------------------------------
// # language: pt
// # UC10 Avaliar. Atores: Produtor, Comprador ou Transporte (o avaliador).
// # Historias: US-19, US-29 e US-30.
//
// Funcionalidade: Avaliar
//   Como participante de uma encomenda
//   Quero avaliar as outras pessoas que participaram nela
//   Para ajudar outros utilizadores a decidir com quem vender, comprar ou transportar
//
//   Contexto:
//     Dado que a Teresa, o Antonio e o Rui tem sessao iniciada na aplicacao
//     E que a encomenda da Teresa ao Antonio, entregue pelo Rui, esta "Entregue"
//
//   Cenario 1: Fluxo principal - avaliar o produtor
//     Quando a Teresa escolhe a encomenda e o participante "Antonio"
//     E da a nota de 5 estrelas com o comentario "Fruta fresca e entrega pontual"
//     E submete a avaliacao
//     Entao a avaliacao fica registada, associada ao Antonio, a Teresa e a encomenda
//     E a media publica de estrelas do Antonio e atualizada
//
//   Cenario 2: Alternativa - avaliar tambem o transportador (Extensao 1a)
//     Dado que a Teresa ja avaliou o Antonio
//     Quando escolhe o participante "Rui" e da a nota de 4 estrelas
//     E submete a avaliacao
//     Entao a avaliacao do Rui fica registada na mesma encomenda
//
//   Cenario 3: Alternativa - o produtor avalia o comprador
//     Quando o Antonio escolhe a encomenda e o participante "Teresa"
//     E da a nota de 5 estrelas
//     E submete a avaliacao
//     Entao a avaliacao fica registada, associada a Teresa, ao Antonio e a encomenda
//
//   Cenario 4: Alternativa - avaliar a frescura do produto (Extensao 2b)
//     Quando a Teresa indica a frescura 4, o estado "Imperfeito" e que o produto nao tem pesticidas
//     E submete a avaliacao do produto
//     Entao a avaliacao do produto fica registada no anuncio
//     E a nota do Antonio nao baixa
//
//   Cenario 5: Excecao - desistir antes de submeter (Extensao 2a)
//     Dado que a Teresa comecou a avaliar o Antonio
//     Quando sai sem submeter
//     Entao nenhuma avaliacao fica registada
//
//   Cenario 6: Excecao - encomenda ainda nao entregue
//     Dado que a encomenda esta "Confirmada"
//     Quando a Teresa tenta avaliar o Antonio
//     Entao a aplicacao nao deixa, porque so se avalia depois de uma encomenda entregue
//
//   Cenario 7: Excecao - avaliacao sem nota
//     Quando a Teresa tenta submeter sem dar uma nota de 1 a 5 estrelas
//     Entao a aplicacao pede uma nota de 1 a 5 estrelas
//
// TABELA DE MAPEAMENTO BDD -> DAFNY (UC10)
// | Passo BDD (UC10)                               | Elemento Dafny que o realiza                                            |
// |------------------------------------------------|-------------------------------------------------------------------------|
// | Dado: sessao iniciada (UC14)                   | IniciarSessao(uid); DiagnosticoAvaliacao -> AvSessaoNaoIniciada         |
// | Dado: encomenda entregue pelo Rui              | AtribuirTransportador; MarcarEncomendaConfirmada; MarcarEncomendaEntregue|
// | Quando: escolhe participante, da nota, submete | RegistarAvaliacao(avaliador, avaliado, eid, nota, comentario)           |
// | Entao: avaliacao registada e associada         | ensures avaliacoes == old(avaliacoes)[id := Avaliacao(id, eid, ...)]    |
// | Entao: media publica atualizada                | ensures somaEstrelas == old + nota && totalAvaliacoes == old + 1        |
// | Dado: encomenda "Confirmada" / Entao: nao deixa| DiagnosticoAvaliacao -> AvEncomendaNaoEntregue; estado inalterado       |
// | Quando: sem nota de 1 a 5 / Entao: pede nota   | NotaEstrelasValida(nota); DiagnosticoAvaliacao -> AvNotaInvalida        |
// | Quando: sai sem submeter / Entao: nada fica    | RegistarAvaliacao nao e chamado; avaliacoes inalterado                  |
// | Cenario 4 (frescura do produto, US-29)         | Fora do modelo (omissao deliberada, ver notas no fim do ficheiro)       |
//
// ----------------------------------------------------------------------------
// TEXTO INTEGRAL DOS CENARIOS BDD (Entregavel 2, Seccao 4 — UC15 Negociar preco)
// ----------------------------------------------------------------------------
// # language: pt
// # UC15 Negociar preco. Atores: Comprador e Produtor.
// # Historias: US-28. Uma negociacao aceite fixa o preco da encomenda.
//
// Funcionalidade: Negociar preco
//   Como comprador
//   Quero propor ao produtor um preco diferente do anunciado
//   Para chegar a um preco justo para os dois antes de encomendar
//
//   Contexto:
//     Dado que a Teresa e o Antonio tem sessao iniciada na aplicacao
//     E que existe um anuncio "Ativo" de "laranjas" do Antonio a "1,20 EUR por kg"
//
//   Cenario 1: Fluxo principal - preco aceite
//     Quando a Teresa propoe "1,00 EUR por kg"
//     E o Antonio aceita a proposta
//     Entao a negociacao passa a "Aceite"
//     E o preco da encomenda da Teresa fica "1,00 EUR por kg"
//
//   Cenario 2: Alternativa - contraproposta
//     Dado que a Teresa propos "1,00 EUR por kg"
//     Quando o Antonio responde com "1,10 EUR por kg"
//     Entao a negociacao passa a "Contraproposta"
//     E a Teresa pode aceitar, propor outro preco ou desistir
//
//   Cenario 3: Excecao - preco rejeitado
//     Dado que a Teresa propos "1,00 EUR por kg"
//     Quando o Antonio rejeita a proposta
//     Entao a negociacao passa a "Rejeitada"
//     E a Teresa continua a poder encomendar a "1,20 EUR por kg"
//
//   Cenario 4: Excecao - preco invalido
//     Quando a Teresa propoe um preco negativo
//     Entao a aplicacao diz que o preco tem de ser um numero igual ou superior a zero
//
// TABELA DE MAPEAMENTO BDD -> DAFNY (UC15)
// | Passo BDD (UC15)                               | Elemento Dafny que o realiza                                            |
// |------------------------------------------------|-------------------------------------------------------------------------|
// | Dado: sessao iniciada (UC14)                   | IniciarSessao(uid); Diagnostico* -> NgSessaoNaoIniciada                 |
// | Dado: anuncio "Ativo" a 1,20 EUR/kg            | PublicarAnuncio; AnuncioVisivelACompradores; precoCentimos == 120       |
// | Quando: a Teresa propoe 1,00 EUR/kg            | ProporPreco("teresa", aid, 100) -> negociacao Aberta                    |
// | Quando: o Antonio aceita                       | AceitarProposta("antonio", nid) -> estado Aceite                        |
// | Entao: preco da encomenda fica 1,00 EUR/kg     | CriarEncomendaNegociada -> precoAcordadoCentimos == preco aceite        |
// | Quando: o Antonio responde 1,10 EUR/kg         | EnviarContraproposta("antonio", nid, 110) -> estado Contraproposta      |
// | Entao: Teresa pode aceitar, propor ou desistir | AceitarProposta / EnviarContraproposta / RetirarProposta (Retirada)     |
// | Quando: o Antonio rejeita                      | RejeitarProposta("antonio", nid) -> estado Rejeitada                    |
// | Entao: continua a poder encomendar a 1,20      | CriarEncomendaPendente(..., anuncios[aid].precoCentimos)                |
// | Quando: preco negativo / Entao: preco >= 0     | PrecoValido(p); DiagnosticoPropostaPreco -> NgPrecoInvalido             |
// | (regra US-28) so uma negociacao aberta         | JaExisteNegociacaoAberta; Valid() [I9] -> NgJaExisteNegociacaoAberta    |
// | (conflito UC01) anuncio expira apos o aceite   | DiagnosticoEncomendaNegociada -> NgAnuncioIndisponivel                  |
// ============================================================================

module WasteMeNotSpec {

  // ==========================================================================
  // 1. MODELO BASE PARTILHADO — TIPOS DE DOMINIO (UC01, UC10, UC15)
  // ==========================================================================
  // Nota arquitetural (Tutorial 3, Seccao 3):
  // Todo o sistema assenta num unico modelo de dados centralizado que contem
  // o estado completo da aplicacao. Alteracoes aos tipos ou invariantes base
  // afetam todas as funcionalidades (UC01, UC10, UC15).

  // Identificadores de entidades de dominio.
  // UtilizadorId usa string legivel ("antonio", "teresa"); restantes entidades
  // usam int gerado monotonicamente para garantir unicidade sem colisoes.
  type UtilizadorId = string
  type AnuncioId = int
  type EncomendaId = int
  type AvaliacaoId = int
  type NegociacaoId = int

  // Tempo logico discreto (em horas desde um instante inicial 0).
  // Permite provar formalmente regras de validade (disponivelAte > relogioAtual)
  // e expiracao sem depender de relogios de sistema nao-deterministas.
  type Timestamp = int

  // Valores monetarios em centimos de euro (ex.: 120 == 1,20 EUR; 0 == oferta).
  // Usar inteiros exatos evita erros de virgula flutuante e mantem aritmetica
  // linear decidivel no SMT solver Z3.
  type Centimos = int

  // Tipo opcional generico (padrao do Tutorial 3 de Dafny).
  datatype Option<T> = None | Some(value: T)

  // Papeis de utilizador no dominio Waste me Not (BC8 / UC13 / UC10).
  // Nota: no diagrama DDD (Fig. 4 do D2), Transporte e tambem designado Distribuidor.
  datatype Papel = Produtor | Comprador | Transporte

  // Estado da conta de um utilizador (BC8 — ContaUtilizador).
  datatype EstadoConta = Ativa | Suspensa

  // Modalidade base de recolha definida pelo produtor (US-04.1 e US-04.2 / LocalRecolhaVO).
  // - NaQuinta: usa a localizacao da quinta do produtor.
  // - PontoEncontro(local): mostra apenas esse ponto e nao a morada exata da quinta.
  datatype ModoRecolha =
    | NaQuinta
    | PontoEncontro(local: string)

  // Ciclo de vida do Anuncio (BC1 + BC7):
  // - PorEnviar: guardado offline na horta sem rede (US-06), invisivel a compradores.
  // - Ativo:     publicado e disponivel enquanto tiver quantidade e nao expirar (UC01).
  // - Retirado:  retirado pelo produtor (US-12) ou descartado apos expirar offline.
  // - Expirado:  ultrapassou a dataLimite definida pelo produtor (US-13.4).
  datatype EstadoAnuncio = PorEnviar | Ativo | Retirado | Expirado

  // Ciclo de vida da Encomenda (BC4 / Invariantes do D2 — partilhado com UC10 e UC15).
  datatype EstadoEncomenda = Pendente | Confirmada | Recusada | Entregue | Cancelada

  // Ciclo de vida da Negociacao de Preco (BC2 / US-28 — preparado para Joao, UC15).
  datatype EstadoNegociacao =
    | Aberta
    | Contraproposta
    | Aceite
    | Rejeitada
    | Retirada
    | Encomendada

  // Resultado do servico externo de reconhecimento por fotografia (UC02 — ACL).
  // - SemSugestao: foto desfocada ou nao reconhecida (US-01.2 / Extensao 1a UC01).
  // - Sugestao(p, q): produto e quantidade estimados pela aplicacao (US-01.1 / US-02).
  datatype SugestaoFoto =
    | SemSugestao
    | Sugestao(produto: string, quantidadeKg: int)

  // Entidade Utilizador (BC8 — ContaUtilizador + perfil Produtor/Comprador/Transporte).
  // somaEstrelas e totalAvaliacoes suportam a coerencia da media de avaliacoes
  // em UC10 (Simao) usando aritmetica inteira exata.
  datatype Utilizador = Utilizador(
    id: UtilizadorId,
    nome: string,
    papel: Papel,
    estadoConta: EstadoConta,
    localQuinta: string,
    somaEstrelas: int,
    totalAvaliacoes: int
  )

  // Rascunho em preenchimento durante o fluxo passo-a-passo de UC01 (Criar anuncio).
  // Usar Option<...> distingue rigorosamente "campo por preencher" (None) de
  // valores validos no limite como 0,00 EUR (Some(0), oferta gratuita — US-03.2).
  // Permite ainda preencher passos em qualquer ordem e preservar dados ja inseridos
  // caso a fotografia falhe (US-01.2).
  datatype RascunhoAnuncio = RascunhoAnuncio(
    produtorId: UtilizadorId,
    temFoto: bool,
    produto: Option<string>,
    quantidadeKg: Option<int>,
    precoCentimos: Option<Centimos>,
    modoRecolha: Option<ModoRecolha>,
    permiteEntrega: bool,
    taxaEntregaCentimos: Centimos,
    disponivelAte: Option<Timestamp>
  )

  // Entidade Anuncio (BC1 — Aggregate Root Anuncio).
  // Guarda quantidadeInicialKg e qtdDisponivelKg para preservar a invariante
  // de conservacao de stock (0 <= qtdDisponivelKg <= quantidadeInicialKg)
  // partilhada com Encomenda (BC4) e Negociacao (BC2).
  datatype Anuncio = Anuncio(
    id: AnuncioId,
    produtorId: UtilizadorId,
    temFoto: bool,
    produto: string,
    quantidadeInicialKg: int,
    qtdDisponivelKg: int,
    precoCentimos: Centimos,
    localRecolhaPublico: string,
    modoRecolha: ModoRecolha,
    permiteEntrega: bool,
    taxaEntregaCentimos: Centimos,
    disponivelAte: Timestamp,
    estado: EstadoAnuncio
  )

  // Entidade Encomenda (BC4 — partilhada entre UC01/US-12, UC10 e UC15).
  datatype Encomenda = Encomenda(
    id: EncomendaId,
    anuncioId: AnuncioId,
    compradorId: UtilizadorId,
    produtorId: UtilizadorId,
    transportadorId: Option<UtilizadorId>,
    qtdReservadaKg: int,
    precoAcordadoCentimos: Centimos,
    estado: EstadoEncomenda
  )

  // Entidade Avaliacao (BC3 — preparada para Simao, UC10 Avaliacao de pessoas).
  datatype Avaliacao = Avaliacao(
    id: AvaliacaoId,
    encomendaId: EncomendaId,
    avaliadorId: UtilizadorId,
    avaliadoId: UtilizadorId,
    notaEstrelas: int,
    comentario: string
  )

  // Entidade Negociacao (BC2 — preparada para Joao, UC15 Negociar preco).
  datatype Negociacao = Negociacao(
    id: NegociacaoId,
    anuncioId: AnuncioId,
    compradorId: UtilizadorId,
    produtorId: UtilizadorId,
    precoInicialCentimos: Centimos,
    precoPropostoCentimos: Centimos,
    ultimoProponenteId: UtilizadorId,
    estado: EstadoNegociacao
  )

  // Codigos de resultado/erro explicitos para operacoes defensivas de UC01.
  // Permitem especificar formalmente todos os cenarios de excecao BDD e provar
  // que nenhuma falha muta indevidamente o estado do sistema.
  datatype ErroAnuncio =
    | SemErro
    | SessaoNaoIniciada
    | UtilizadorNaoProdutor
    | ContaSuspensa
    | FotografiaSemUtilidade
    | ProdutoInvalido
    | QuantidadeInvalida
    | PrecoInvalido
    | LocalRecolhaInvalido
    | TaxaEntregaInvalida
    | DataLimiteInvalida
    | RascunhoIncompleto
    | AnuncioInexistente
    | NaoEProprietario
    | EstadoAnuncioInvalido
    | RascunhoExpirado
    | EncomendasAtivasExistentes

  // Codigos de resultado/erro de UC10 (Avaliar — Simao Carvalho).
  // Prefixo "Av" evita colisao de nomes de construtores com ErroAnuncio.
  datatype ErroAvaliacao =
    | AvOk
    | AvSessaoNaoIniciada
    | AvEncomendaInexistente
    | AvEncomendaNaoEntregue
    | AvNaoParticipante
    | AvAutoAvaliacao
    | AvNotaInvalida
    | AvDuplicada

  // Resultados de operacoes de UC15 (Negociar preco).
  datatype ErroNegociacao =
    | NgOk
    | NgSessaoNaoIniciada
    | NgUtilizadorNaoComprador
    | NgUtilizadorNaoProdutor
    | NgAnuncioInexistente
    | NgAnuncioIndisponivel
    | NgPrecoInvalido
    | NgPrecoIgualAoAnuncio
    | NgJaExisteNegociacaoAberta
    | NgNegociacaoInexistente
    | NgNegociacaoFechada
    | NgNaoParticipante
    | NgNaoEOTurno
    | NgPrecoIgualAoAtual
    | NgNegociacaoNaoAceite
    | NgQuantidadeInvalida
    | NgStockInsuficiente

  // ==========================================================================
  // 2. PREDICADOS DE REGRAS DE NEGOCIO (PARTILHADOS POR ESPECIFICACAO E CODIGO)
  // ==========================================================================
  // Requisito 2 do Tutorial 3: regras de negocio expressas como predicados
  // executaveis nomeados, usados simultaneamente nos contratos (requires/ensures/
  // Valid) e na implementacao, impedindo divergencia entre especificacao e codigo.

  // Regra US-01 / US-02: o nome do produto nao pode ser vazio.
  predicate ProdutoValido(produto: string) {
    |produto| > 0
  }

  // Regra US-02.2: a quantidade anunciada tem de ser estritamente maior que zero.
  predicate QuantidadeValida(qtdKg: int) {
    qtdKg > 0
  }

  // Regra US-03.3 / DDD Inv. 2: o preco tem de ser igual ou superior a zero
  // (onde 0 centimos == 0,00 EUR representa oferta gratuita).
  predicate PrecoValido(precoCentimos: Centimos) {
    precoCentimos >= 0
  }

  // Regra US-03.2: 0,00 EUR identifica o anuncio como oferta gratuita (sem pagamento).
  predicate EOfertaGratuita(precoCentimos: Centimos) {
    precoCentimos == 0
  }

  // Regra US-04 / UC01: a data limite ("disponivel ate") tem de ser estritamente
  // posterior ao instante atual no momento da submissao/publicacao.
  predicate DataLimiteValida(disponivelAte: Timestamp, agora: Timestamp) {
    disponivelAte > agora
  }

  // Regra US-04.1 e US-04.2: local de recolha publico resultante da escolha do
  // produtor. Em PontoEncontro, mostra esse ponto e nao a morada da quinta.
  function ResolverLocalRecolha(modo: ModoRecolha, localQuinta: string): string {
    match modo
    case NaQuinta => localQuinta
    case PontoEncontro(local) => local
  }

  // Valida que o local de recolha escolhido nao esta vazio.
  predicate ModoRecolhaValido(modo: ModoRecolha, localQuinta: string) {
    |ResolverLocalRecolha(modo, localQuinta)| > 0
  }

  // Regra US-04.3: se o anuncio permite entrega, a taxa de transporte tem de ser >= 0;
  // se nao permite entrega, a taxa de transporte deve ser 0.
  predicate TaxaEntregaValida(permiteEntrega: bool, taxaCentimos: Centimos) {
    if permiteEntrega then taxaCentimos >= 0 else taxaCentimos == 0
  }

  // Verifica se todos os campos obrigatorios do rascunho ja foram preenchidos.
  predicate CamposRascunhoPreenchidos(r: RascunhoAnuncio) {
    r.produto.Some? &&
    r.quantidadeKg.Some? &&
    r.precoCentimos.Some? &&
    r.modoRecolha.Some? &&
    r.disponivelAte.Some?
  }

  // Regra central de UC01 ("anuncio so publicado completo"):
  // verifica simultaneamente todos os campos obrigatorios e regras de validade
  // de um rascunho antes de criar o Anuncio.
  predicate RascunhoCompletoEValido(r: RascunhoAnuncio, u: Utilizador, agora: Timestamp) {
    CamposRascunhoPreenchidos(r) &&
    ProdutoValido(r.produto.value) &&
    QuantidadeValida(r.quantidadeKg.value) &&
    PrecoValido(r.precoCentimos.value) &&
    ModoRecolhaValido(r.modoRecolha.value, u.localQuinta) &&
    TaxaEntregaValida(r.permiteEntrega, r.taxaEntregaCentimos) &&
    DataLimiteValida(r.disponivelAte.value, agora)
  }

  // Regra US-01.1 / US-13.4: quando e que um anuncio esta visivel aos compradores?
  // Apenas quando esta Ativo, tem stock positivo e ainda nao expirou.
  // Anuncios PorEnviar (offline), Retirados ou Expirados NUNCA sao visiveis.
  predicate AnuncioVisivelACompradores(a: Anuncio, agora: Timestamp) {
    a.estado == Ativo && a.qtdDisponivelKg > 0 && a.disponivelAte > agora
  }

  // Regra US-12.3: encomenda ativa que impede a retirada imediata de um anuncio.
  predicate EncomendaAtiva(e: Encomenda) {
    e.estado == Pendente || e.estado == Confirmada
  }

  // Regra US-19 / UC10 (Simao): classificacao valida entre 1 e 5 estrelas.
  predicate NotaEstrelasValida(nota: int) {
    1 <= nota <= 5
  }

  // Regra UC10 (Simao): verifica se um utilizador participou numa encomenda.
  predicate ParticipouNaEncomenda(uid: UtilizadorId, e: Encomenda) {
    uid == e.compradorId ||
    uid == e.produtorId ||
    (e.transportadorId.Some? && uid == e.transportadorId.value)
  }

  // Regra US-28 / UC15 (Joao): negociacao ainda em curso (proposta ou contraproposta).
  predicate NegociacaoAberta(n: Negociacao) {
    n.estado == Aberta || n.estado == Contraproposta
  }

  // Fabrica de rascunho vazio associado a um produtor.
  function RascunhoVazio(produtorId: UtilizadorId): RascunhoAnuncio {
    RascunhoAnuncio(
      produtorId,
      false,
      None,
      None,
      None,
      None,
      false,
      0,
      None
    )
  }

  // ==========================================================================
  // 3. CLASSE CENTRALIZADA DO SISTEMA: WasteMeNot
  // ==========================================================================
  // Interacao entre cenarios (Tutorial 3, Requisito 3):
  // - Todos os cenarios de UC01 partilham `anuncios`, `ordemAnuncios`,
  //   `rascunhos`, `sessoesAtivas` e `relogioAtual`.
  // - UC01 partilha `utilizadores`, `anuncios` e `encomendas` com UC10 (Simao)
  //   e UC15 (Joao). As condicoes de fronteira (frame conditions) de UC01
  //   garantem que criar/publicar/sincronizar um anuncio NUNCA altera anuncios
  //   ja existentes nem corrompe encomendas, avaliacoes ou negociacoes.
  // - Conflitos resolvidos pelo invariante Valid():
  //   (1) Offline (US-06) vs Expiracao (US-13.4): nenhum anuncio Ativo pode ter
  //       disponivelAte <= relogioAtual. Logo, SincronizarAnuncioOffline recusa
  //       automaticamente publicar um rascunho PorEnviar cuja validade expirou.
  //   (2) Publicar (UC01) vs Retirar com encomendas ativas (US-12.3):
  //       RetirarAnuncio verifica TemEncomendasAtivas(anuncioId) e bloqueia a
  //       retirada enquanto houver encomendas Pendente ou Confirmada.
  //   (3) Fotografia desfocada (US-01.2) vs Preenchimento em curso:
  //       AplicarSugestaoFoto com SemSugestao preserva intacto o rascunho atual
  //       e nunca cria um anuncio incompleto.

  class WasteMeNot {
    // Relogio logico do sistema (horas).
    var relogioAtual: Timestamp

    // Contadores monotonicos para atribuicao de IDs frescos e unicos.
    var proximoAnuncioId: AnuncioId
    var proximaEncomendaId: EncomendaId
    var proximaAvaliacaoId: AvaliacaoId
    var proximaNegociacaoId: NegociacaoId

    // Repositorio central de contas e sessoes ativas (BC8 / UC13 / UC14).
    var utilizadores: map<UtilizadorId, Utilizador>
    var sessoesAtivas: set<UtilizadorId>

    // Repositorio central de anuncios publicados/offline/retirados/expirados (BC1/BC7).
    var anuncios: map<AnuncioId, Anuncio>
    // Sequencia ordenada de IDs de anuncios (sem duplicados), usada para iteracao
    // determinista e verificada em ciclos while (expiracao e listagem).
    var ordemAnuncios: seq<AnuncioId>

    // Rascunho de anuncio em preenchimento por cada produtor durante o fluxo UC01.
    var rascunhos: map<UtilizadorId, RascunhoAnuncio>

    // Repositorio de encomendas (BC4 — usado em US-12 e partilhado com UC10/UC15).
    var encomendas: map<EncomendaId, Encomenda>

    // Repositorio de avaliacoes (BC3 — reservado e validado para Simao, UC10).
    var avaliacoes: map<AvaliacaoId, Avaliacao>

    // Repositorio de negociacoes de preco (BC2 — reservado e validado para Joao, UC15).
    var negociacoes: map<NegociacaoId, Negociacao>

    // ------------------------------------------------------------------------
    // INVARIANTE DE CLASSE: ghost predicate Valid()
    // ------------------------------------------------------------------------
    // Assumido e restabelecido por todos os metodos da classe.
    ghost predicate Valid()
      reads this
    {
      // [I1] O relogio logico e os contadores de IDs sao sempre nao-negativos.
      relogioAtual >= 0 &&
      proximoAnuncioId >= 0 &&
      proximaEncomendaId >= 0 &&
      proximaAvaliacaoId >= 0 &&
      proximaNegociacaoId >= 0 &&

      // [I2] Consistencia de utilizadores: cada chave coincide com u.id,
      // produtores possuem localQuinta definido e a soma de estrelas e coerente
      // com o total de avaliacoes (media sempre em [1, 5] quando total > 0).
      (forall uid :: uid in utilizadores ==>
        utilizadores[uid].id == uid &&
        |utilizadores[uid].nome| > 0 &&
        (utilizadores[uid].papel == Produtor ==> |utilizadores[uid].localQuinta| > 0) &&
        utilizadores[uid].totalAvaliacoes >= 0 &&
        utilizadores[uid].totalAvaliacoes <= utilizadores[uid].somaEstrelas &&
        utilizadores[uid].somaEstrelas <= 5 * utilizadores[uid].totalAvaliacoes) &&

      // [I3] Sessoes ativas (UC14): so utilizadores registados com conta Ativa
      // podem ter sessao iniciada.
      (forall uid :: uid in sessoesAtivas ==>
        uid in utilizadores && utilizadores[uid].estadoConta == Ativa) &&

      // [I4] Integridade estrutural e invariantes de dominio de todos os anuncios
      // (BC1 — UC01): ID unico e inferior a proximoAnuncioId, produtor registado
      // com papel Produtor, produto nao vazio, quantidade inicial positiva,
      // conservacao de stock (0 <= qtdDisponivelKg <= quantidadeInicialKg),
      // preco >= 0, local de recolha e taxa validos, e nenhum anuncio Ativo
      // pode estar expirado face ao relogio atual.
      (forall aid :: aid in anuncios ==>
        var a := anuncios[aid];
        a.id == aid &&
        0 <= aid < proximoAnuncioId &&
        a.produtorId in utilizadores &&
        utilizadores[a.produtorId].papel == Produtor &&
        ProdutoValido(a.produto) &&
        QuantidadeValida(a.quantidadeInicialKg) &&
        0 <= a.qtdDisponivelKg <= a.quantidadeInicialKg &&
        PrecoValido(a.precoCentimos) &&
        a.localRecolhaPublico == ResolverLocalRecolha(a.modoRecolha, utilizadores[a.produtorId].localQuinta) &&
        ModoRecolhaValido(a.modoRecolha, utilizadores[a.produtorId].localQuinta) &&
        TaxaEntregaValida(a.permiteEntrega, a.taxaEntregaCentimos) &&
        a.disponivelAte > 0 &&
        (a.estado == Ativo ==> a.disponivelAte > relogioAtual)) &&

      // [I5] Bijecao entre ordemAnuncios e anuncios.Keys, sem duplicados.
      (forall i :: 0 <= i < |ordemAnuncios| ==> ordemAnuncios[i] in anuncios) &&
      (forall aid :: aid in anuncios ==> aid in ordemAnuncios) &&
      (forall i, j :: 0 <= i < j < |ordemAnuncios| ==> ordemAnuncios[i] != ordemAnuncios[j]) &&

      // [I6] Rascunhos em curso (UC01): cada rascunho pertence a um produtor
      // registado e qualquer valor ja preenchido no rascunho respeita as regras
      // de validade (quantidade > 0, preco >= 0, produto nao vazio, taxa valida).
      (forall pid :: pid in rascunhos ==>
        var r := rascunhos[pid];
        r.produtorId == pid &&
        pid in utilizadores &&
        utilizadores[pid].papel == Produtor &&
        (r.produto.Some? ==> ProdutoValido(r.produto.value)) &&
        (r.quantidadeKg.Some? ==> QuantidadeValida(r.quantidadeKg.value)) &&
        (r.precoCentimos.Some? ==> PrecoValido(r.precoCentimos.value)) &&
        (r.modoRecolha.Some? ==> ModoRecolhaValido(r.modoRecolha.value, utilizadores[pid].localQuinta)) &&
        TaxaEntregaValida(r.permiteEntrega, r.taxaEntregaCentimos)) &&

      // [I7] Integridade de encomendas (BC4 — partilhada com UC10, UC15 e US-12):
      // referencia anuncio e intervenientes registados, quantidade > 0 e preco >= 0.
      (forall eid :: eid in encomendas ==>
        var e := encomendas[eid];
        e.id == eid &&
        0 <= eid < proximaEncomendaId &&
        e.anuncioId in anuncios &&
        e.compradorId in utilizadores &&
        utilizadores[e.compradorId].papel == Comprador &&
        e.produtorId == anuncios[e.anuncioId].produtorId &&
        (e.transportadorId.Some? ==>
          e.transportadorId.value in utilizadores &&
          utilizadores[e.transportadorId.value].papel == Transporte) &&
        QuantidadeValida(e.qtdReservadaKg) &&
        PrecoValido(e.precoAcordadoCentimos)) &&

      // [I8] Invariantes base de avaliacoes (BC3 — preparado para Simao, UC10):
      // nota entre 1 e 5, apenas para encomendas Entregues, avaliador != avaliado,
      // ambos participantes na encomenda, sem avaliacao duplicada.
      (forall avid :: avid in avaliacoes ==>
        var av := avaliacoes[avid];
        av.id == avid &&
        0 <= avid < proximaAvaliacaoId &&
        av.encomendaId in encomendas &&
        encomendas[av.encomendaId].estado == Entregue &&
        av.avaliadorId in utilizadores &&
        av.avaliadoId in utilizadores &&
        av.avaliadorId != av.avaliadoId &&
        ParticipouNaEncomenda(av.avaliadorId, encomendas[av.encomendaId]) &&
        ParticipouNaEncomenda(av.avaliadoId, encomendas[av.encomendaId]) &&
        NotaEstrelasValida(av.notaEstrelas)) &&
      (forall av1, av2 :: av1 in avaliacoes && av2 in avaliacoes && av1 != av2 ==>
        !(avaliacoes[av1].encomendaId == avaliacoes[av2].encomendaId &&
          avaliacoes[av1].avaliadorId == avaliacoes[av2].avaliadorId &&
          avaliacoes[av1].avaliadoId == avaliacoes[av2].avaliadoId)) &&

      // [I9] Invariantes base de negociacoes (BC2 — preparado para Joao, UC15):
      // precos >= 0, referencias validas, e no maximo UMA proposta aberta
      // (Aberta ou Contraproposta) por par (anuncio, comprador).
      (forall nid :: nid in negociacoes ==>
        var n := negociacoes[nid];
        n.id == nid &&
        0 <= nid < proximaNegociacaoId &&
        n.anuncioId in anuncios &&
        n.compradorId in utilizadores &&
        utilizadores[n.compradorId].papel == Comprador &&
        n.produtorId == anuncios[n.anuncioId].produtorId &&
        (n.ultimoProponenteId == n.compradorId || n.ultimoProponenteId == n.produtorId) &&
        PrecoValido(n.precoInicialCentimos) &&
        PrecoValido(n.precoPropostoCentimos)) &&
      (forall n1, n2 ::
        n1 in negociacoes && n2 in negociacoes && n1 != n2 &&
        NegociacaoAberta(negociacoes[n1]) && NegociacaoAberta(negociacoes[n2]) ==>
          !(negociacoes[n1].anuncioId == negociacoes[n2].anuncioId &&
            negociacoes[n1].compradorId == negociacoes[n2].compradorId))
    }

    // ------------------------------------------------------------------------
    // PREDICADOS AUXILIARES DE CONSULTA SOBRE O ESTADO DA CLASSE
    // ------------------------------------------------------------------------

    // Pre-condicao de UC01 ("Dado que o Antonio tem sessao iniciada na aplicacao" — UC14):
    // verifica se o utilizador esta registado, tem sessao ativa, conta ativa e e Produtor.
    predicate ProdutorAutenticado(uid: UtilizadorId)
      reads this
    {
      uid in utilizadores &&
      uid in sessoesAtivas &&
      utilizadores[uid].estadoConta == Ativa &&
      utilizadores[uid].papel == Produtor
    }

    // Verifica se um anuncio possui alguma encomenda Pendente ou Confirmada (US-12.3).
    predicate TemEncomendasAtivas(aid: AnuncioId)
      reads this
    {
      exists eid :: eid in encomendas &&
        encomendas[eid].anuncioId == aid &&
        EncomendaAtiva(encomendas[eid])
    }

    // ------------------------------------------------------------------------
    // CONSTRUTOR DO SISTEMA CENTRALIZADO
    // ------------------------------------------------------------------------

    // Inicializa a plataforma num instante inicial valido sem registos previos.
    constructor(horaInicial: Timestamp)
      requires horaInicial >= 0
      ensures Valid()
      ensures relogioAtual == horaInicial
      ensures utilizadores == map[]
      ensures sessoesAtivas == {}
      ensures anuncios == map[]
      ensures ordemAnuncios == []
      ensures rascunhos == map[]
      ensures encomendas == map[]
      ensures avaliacoes == map[]
      ensures negociacoes == map[]
      ensures proximoAnuncioId == 0
      ensures proximaEncomendaId == 0
      ensures proximaAvaliacaoId == 0
      ensures proximaNegociacaoId == 0
    {
      relogioAtual := horaInicial;
      proximoAnuncioId := 0;
      proximaEncomendaId := 0;
      proximaAvaliacaoId := 0;
      proximaNegociacaoId := 0;
      utilizadores := map[];
      sessoesAtivas := {};
      anuncios := map[];
      ordemAnuncios := [];
      rascunhos := map[];
      encomendas := map[];
      avaliacoes := map[];
      negociacoes := map[];
    }

    // ------------------------------------------------------------------------
    // OPERACOES BASE DE UTILIZADORES E SESSOES (UC13 / UC14 — BASE PARTILHADA)
    // ------------------------------------------------------------------------

    // Regista um novo utilizador (Produtor, Comprador ou Transporte) no sistema (UC13).
    method RegistarUtilizador(uid: UtilizadorId, nome: string, papel: Papel, localQuinta: string)
      requires Valid()
      requires uid !in utilizadores
      requires |nome| > 0
      requires papel == Produtor ==> |localQuinta| > 0
      modifies this
      ensures Valid()
      ensures utilizadores == old(utilizadores)[uid := Utilizador(uid, nome, papel, Ativa, localQuinta, 0, 0)]
      // Frame conditions: restantes repositorios permanecem inalterados.
      ensures relogioAtual == old(relogioAtual)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      utilizadores := utilizadores[uid := Utilizador(uid, nome, papel, Ativa, localQuinta, 0, 0)];
    }

    // Inicia sessao para um utilizador com conta Ativa (UC14 — pre-condicao de UC01).
    method IniciarSessao(uid: UtilizadorId)
      requires Valid()
      requires uid in utilizadores && utilizadores[uid].estadoConta == Ativa
      modifies this
      ensures Valid()
      ensures uid in sessoesAtivas
      ensures sessoesAtivas == old(sessoesAtivas) + {uid}
      // Frame conditions
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      sessoesAtivas := sessoesAtivas + {uid};
    }

    // Termina a sessao de um utilizador.
    method TerminarSessao(uid: UtilizadorId)
      requires Valid()
      modifies this
      ensures Valid()
      ensures uid !in sessoesAtivas
      ensures sessoesAtivas == old(sessoesAtivas) - {uid}
      // Frame conditions
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      sessoesAtivas := sessoesAtivas - {uid};
    }

    // Auxiliar partilhado: cria uma encomenda Pendente sobre um anuncio Ativo,
    // preservando conservacao de stock. Usado para verificar o conflito de US-12.3
    // (retirar anuncio com encomenda ativa) e como apoio aos testes de UC10/UC15.
    method {:timeLimit 120} CriarEncomendaPendente(
      compradorId: UtilizadorId,
      anuncioId: AnuncioId,
      qtdKg: int,
      precoAcordado: Centimos
    ) returns (eid: EncomendaId)
      requires Valid()
      requires compradorId in utilizadores && utilizadores[compradorId].papel == Comprador
      requires compradorId in sessoesAtivas
      requires anuncioId in anuncios
      requires AnuncioVisivelACompradores(anuncios[anuncioId], relogioAtual)
      requires QuantidadeValida(qtdKg) && qtdKg <= anuncios[anuncioId].qtdDisponivelKg
      requires PrecoValido(precoAcordado)
      modifies this
      ensures Valid()
      ensures eid == old(proximaEncomendaId)
      ensures proximaEncomendaId == old(proximaEncomendaId) + 1
      ensures encomendas == old(encomendas)[eid := Encomenda(
        eid, anuncioId, compradorId, old(anuncios)[anuncioId].produtorId, None, qtdKg, precoAcordado, Pendente
      )]
      ensures TemEncomendasAtivas(anuncioId)
      ensures anuncios == old(anuncios)[anuncioId := old(anuncios)[anuncioId].(qtdDisponivelKg := old(anuncios)[anuncioId].qtdDisponivelKg - qtdKg)]
      // Frame conditions
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures rascunhos == old(rascunhos)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      ensures proximaAvaliacaoId == old(proximaAvaliacaoId)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      var a := anuncios[anuncioId];
      eid := proximaEncomendaId;
      proximaEncomendaId := proximaEncomendaId + 1;
      var novoAnuncio := a.(qtdDisponivelKg := a.qtdDisponivelKg - qtdKg);
      anuncios := anuncios[anuncioId := novoAnuncio];
      encomendas := encomendas[eid := Encomenda(
        eid, anuncioId, compradorId, a.produtorId, None, qtdKg, precoAcordado, Pendente
      )];
      // Testemunha explicita para o quantificador existencial de TemEncomendasAtivas(anuncioId).
      assert eid in encomendas && encomendas[eid].anuncioId == anuncioId && EncomendaAtiva(encomendas[eid]);
    }

    // ========================================================================
    // 4. UC01 — CRIAR ANUNCIO (DANIEL RIBEIRO)
    //    Contratos (requires/ensures/frame) + Implementacao Verificada
    // ========================================================================

    // Funcao auxiliar de diagnostico de autenticacao/autorizacao de produtor (UC14).
    function VerificarProdutorAutenticado(uid: UtilizadorId): ErroAnuncio
      reads this
    {
      if uid !in utilizadores then SessaoNaoIniciada
      else if utilizadores[uid].estadoConta != Ativa then ContaSuspensa
      else if uid !in sessoesAtivas then SessaoNaoIniciada
      else if utilizadores[uid].papel != Produtor then UtilizadorNaoProdutor
      else SemErro
    }

    // ------------------------------------------------------------------------
    // Passo 1 do UC01 (inclui UC02): Aplicar sugestao por fotografia
    // ------------------------------------------------------------------------
    // Cenario 1 (BDD): "Dado que o Antonio tirou uma fotografia a fruta
    //                   E que a aplicacao sugeriu 'laranjas' e '12 kg'"
    // Cenario 3 (BDD): "Dado que a fotografia esta desfocada e a aplicacao nao
    //                   identifica o produto / Quando tenta continuar /
    //                   Entao pede outra fotografia ou deixa-o indicar a mao
    //                   E mantem o que ele ja tinha preenchido"
    method AplicarSugestaoFoto(produtorId: UtilizadorId, sugestao: SugestaoFoto)
      returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      // Caso 1: produtor sem sessao ou sem papel Produtor -> falha sem alterar nada.
      ensures !ProdutorAutenticado(produtorId) ==>
        !ok && erro == VerificarProdutorAutenticado(produtorId) &&
        rascunhos == old(rascunhos)
      // Caso 2: fotografia desfocada (SemSugestao) ou sugestao invalida do servico UC02
      // -> devolve FotografiaSemUtilidade e MANTEM o que o produtor ja tinha preenchido.
      ensures (ProdutorAutenticado(produtorId) &&
               (sugestao.SemSugestao? ||
                !ProdutoValido(sugestao.produto) ||
                !QuantidadeValida(sugestao.quantidadeKg))) ==>
        !ok && erro == FotografiaSemUtilidade &&
        rascunhos == old(rascunhos)
      // Caso 3: sugestao valida -> guarda foto, produto e quantidade preservando
      // preco/recolha/validade eventualmente ja preenchidos no rascunho.
      ensures (ProdutorAutenticado(produtorId) &&
               sugestao.Sugestao? &&
               ProdutoValido(sugestao.produto) &&
               QuantidadeValida(sugestao.quantidadeKg)) ==>
        ok && erro == SemErro &&
        rascunhos == old(rascunhos)[produtorId :=
          (if produtorId in old(rascunhos) then old(rascunhos)[produtorId] else RascunhoVazio(produtorId)).(
            temFoto := true,
            produto := Some(sugestao.produto),
            quantidadeKg := Some(sugestao.quantidadeKg)
          )]
      // Garantia minima (UC01 Cockburn): nenhum anuncio e criado nem alterado;
      // rascunhos de outros produtores e restantes entidades permanecem intactos.
      ensures forall p :: p in old(rascunhos) && p != produtorId ==>
        p in rascunhos && rascunhos[p] == old(rascunhos)[p]
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId);
      }
      match sugestao {
        case SemSugestao =>
          // Foto desfocada: nao altera rascunhos (preserva dados ja preenchidos).
          return false, FotografiaSemUtilidade;
        case Sugestao(prod, qtd) =>
          if !ProdutoValido(prod) || !QuantidadeValida(qtd) {
            return false, FotografiaSemUtilidade;
          }
          var base := if produtorId in rascunhos then rascunhos[produtorId] else RascunhoVazio(produtorId);
          var atualizado := base.(
            temFoto := true,
            produto := Some(prod),
            quantidadeKg := Some(qtd)
          );
          rascunhos := rascunhos[produtorId := atualizado];
          return true, SemErro;
      }
    }

    // ------------------------------------------------------------------------
    // Passo 2a do UC01 / US-02 / Extensao 1a: Confirmar, corrigir ou indicar a mao
    // produto e quantidade
    // ------------------------------------------------------------------------
    // Cenario 2 (BDD): "Quando o Antonio altera o produto para 'laranjas' e a
    //                   quantidade para '12 kg' / Entao o anuncio passa a mostrar
    //                   'laranjas' e '12 kg'"
    // Cenario 4 (BDD): "Dado que o Antonio deixou a quantidade vazia (ou <= 0) /
    //                   Quando tenta continuar / Entao pede quantidade > 0 e nao avanca"
    method ConfirmarOuCorrigirProdutoEQuantidade(
      produtorId: UtilizadorId,
      produto: string,
      quantidadeKg: int
    ) returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      // Rejeicao se nao autenticado como produtor.
      ensures !ProdutorAutenticado(produtorId) ==>
        !ok && erro == VerificarProdutorAutenticado(produtorId) &&
        rascunhos == old(rascunhos)
      // Rejeicao se produto vazio (US-01.2 / US-02).
      ensures ProdutorAutenticado(produtorId) && !ProdutoValido(produto) ==>
        !ok && erro == ProdutoInvalido && rascunhos == old(rascunhos)
      // Rejeicao se quantidade <= 0 (Cenario 4 BDD / US-02.2): nao avanca nem altera estado.
      ensures ProdutorAutenticado(produtorId) && ProdutoValido(produto) && !QuantidadeValida(quantidadeKg) ==>
        !ok && erro == QuantidadeInvalida && rascunhos == old(rascunhos)
      // Sucesso: atualiza produto e quantidade no rascunho preservando os outros campos.
      ensures ProdutorAutenticado(produtorId) && ProdutoValido(produto) && QuantidadeValida(quantidadeKg) ==>
        ok && erro == SemErro &&
        rascunhos == old(rascunhos)[produtorId :=
          (if produtorId in old(rascunhos) then old(rascunhos)[produtorId] else RascunhoVazio(produtorId)).(
            produto := Some(produto),
            quantidadeKg := Some(quantidadeKg)
          )]
      // Frame conditions (Garantia minima: nenhum anuncio criado nem alterado).
      ensures forall p :: p in old(rascunhos) && p != produtorId ==>
        p in rascunhos && rascunhos[p] == old(rascunhos)[p]
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId);
      }
      if !ProdutoValido(produto) {
        return false, ProdutoInvalido;
      }
      if !QuantidadeValida(quantidadeKg) {
        return false, QuantidadeInvalida;
      }
      var base := if produtorId in rascunhos then rascunhos[produtorId] else RascunhoVazio(produtorId);
      var atualizado := base.(
        produto := Some(produto),
        quantidadeKg := Some(quantidadeKg)
      );
      rascunhos := rascunhos[produtorId := atualizado];
      return true, SemErro;
    }

    // ------------------------------------------------------------------------
    // Passo 2b do UC01 / US-03: Definir o preco do anuncio (incluindo oferta 0 EUR)
    // ------------------------------------------------------------------------
    // Cenario 1 (BDD): "E define o preco de '1,20 EUR por kg'" -> precoCentimos == 120
    // Cenario 5 (BDD): "Dado que o Antonio escreveu um preco negativo /
    //                   Entao diz que o preco tem de ser >= 0"
    // Cenario 6 (BDD): "Quando indica o preco '0,00 EUR' / Entao aparece como oferta"
    method DefinirPreco(produtorId: UtilizadorId, precoCentimos: Centimos)
      returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      // Rejeicao se nao autenticado como produtor.
      ensures !ProdutorAutenticado(produtorId) ==>
        !ok && erro == VerificarProdutorAutenticado(produtorId) &&
        rascunhos == old(rascunhos)
      // Rejeicao se preco < 0 (Cenario 5 BDD / US-03.3).
      ensures ProdutorAutenticado(produtorId) && !PrecoValido(precoCentimos) ==>
        !ok && erro == PrecoInvalido && rascunhos == old(rascunhos)
      // Sucesso se preco >= 0 (incluindo 0 == oferta gratuita, Cenario 6 / US-03.2).
      ensures ProdutorAutenticado(produtorId) && PrecoValido(precoCentimos) ==>
        ok && erro == SemErro &&
        (EOfertaGratuita(precoCentimos) <==> precoCentimos == 0) &&
        rascunhos == old(rascunhos)[produtorId :=
          (if produtorId in old(rascunhos) then old(rascunhos)[produtorId] else RascunhoVazio(produtorId)).(
            precoCentimos := Some(precoCentimos)
          )]
      // Frame conditions
      ensures forall p :: p in old(rascunhos) && p != produtorId ==>
        p in rascunhos && rascunhos[p] == old(rascunhos)[p]
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId);
      }
      if !PrecoValido(precoCentimos) {
        return false, PrecoInvalido;
      }
      var base := if produtorId in rascunhos then rascunhos[produtorId] else RascunhoVazio(produtorId);
      var atualizado := base.(precoCentimos := Some(precoCentimos));
      rascunhos := rascunhos[produtorId := atualizado];
      return true, SemErro;
    }

    // ------------------------------------------------------------------------
    // Passo 2c do UC01 / US-04: Definir recolha, entrega opcional e data limite
    // ------------------------------------------------------------------------
    // Cenario 1 (BDD): "E escolhe 'Na minha quinta' e 'Disponivel ate amanha'"
    // US-04.2: "Ponto de encontro" mostra esse ponto e nao a morada exata da quinta.
    // US-04.3: "Entrega com taxa" ativa entrega com taxa >= 0.
    method DefinirRecolhaEValidade(
      produtorId: UtilizadorId,
      modo: ModoRecolha,
      permiteEntrega: bool,
      taxaEntregaCentimos: Centimos,
      disponivelAte: Timestamp
    ) returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      // Rejeicao se nao autenticado como produtor.
      ensures !ProdutorAutenticado(produtorId) ==>
        !ok && erro == VerificarProdutorAutenticado(produtorId) &&
        rascunhos == old(rascunhos)
      // Rejeicao se local de recolha vazio (ex.: PontoEncontro("")).
      ensures (ProdutorAutenticado(produtorId) &&
               !ModoRecolhaValido(modo, utilizadores[produtorId].localQuinta)) ==>
        !ok && erro == LocalRecolhaInvalido && rascunhos == old(rascunhos)
      // Rejeicao se taxa de entrega incoerente (negativa ou nao-zero sem entrega).
      ensures (ProdutorAutenticado(produtorId) &&
               ModoRecolhaValido(modo, utilizadores[produtorId].localQuinta) &&
               !TaxaEntregaValida(permiteEntrega, taxaEntregaCentimos)) ==>
        !ok && erro == TaxaEntregaInvalida && rascunhos == old(rascunhos)
      // Rejeicao se data limite nao e posterior ao momento atual.
      ensures (ProdutorAutenticado(produtorId) &&
               ModoRecolhaValido(modo, utilizadores[produtorId].localQuinta) &&
               TaxaEntregaValida(permiteEntrega, taxaEntregaCentimos) &&
               !DataLimiteValida(disponivelAte, relogioAtual)) ==>
        !ok && erro == DataLimiteInvalida && rascunhos == old(rascunhos)
      // Sucesso: atualiza recolha, entrega e data limite preservando produto e preco.
      ensures (ProdutorAutenticado(produtorId) &&
               ModoRecolhaValido(modo, utilizadores[produtorId].localQuinta) &&
               TaxaEntregaValida(permiteEntrega, taxaEntregaCentimos) &&
               DataLimiteValida(disponivelAte, relogioAtual)) ==>
        ok && erro == SemErro &&
        rascunhos == old(rascunhos)[produtorId :=
          (if produtorId in old(rascunhos) then old(rascunhos)[produtorId] else RascunhoVazio(produtorId)).(
            modoRecolha := Some(modo),
            permiteEntrega := permiteEntrega,
            taxaEntregaCentimos := taxaEntregaCentimos,
            disponivelAte := Some(disponivelAte)
          )]
      // Frame conditions
      ensures forall p :: p in old(rascunhos) && p != produtorId ==>
        p in rascunhos && rascunhos[p] == old(rascunhos)[p]
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId);
      }
      var u := utilizadores[produtorId];
      if !ModoRecolhaValido(modo, u.localQuinta) {
        return false, LocalRecolhaInvalido;
      }
      if !TaxaEntregaValida(permiteEntrega, taxaEntregaCentimos) {
        return false, TaxaEntregaInvalida;
      }
      if !DataLimiteValida(disponivelAte, relogioAtual) {
        return false, DataLimiteInvalida;
      }
      var base := if produtorId in rascunhos then rascunhos[produtorId] else RascunhoVazio(produtorId);
      var atualizado := base.(
        modoRecolha := Some(modo),
        permiteEntrega := permiteEntrega,
        taxaEntregaCentimos := taxaEntregaCentimos,
        disponivelAte := Some(disponivelAte)
      );
      rascunhos := rascunhos[produtorId := atualizado];
      return true, SemErro;
    }

    // ------------------------------------------------------------------------
    // Passo 3 do UC01 / US-01.1 / US-06.1: Publicar anuncio (com ou sem rede)
    // ------------------------------------------------------------------------
    // Cenario 1 (BDD): "E carrega em 'Publicar' / Entao o anuncio fica visivel
    //                   aos compradores proximos"
    // Cenario 7 (BDD): "Dado que o Antonio preencheu o anuncio e o telemovel nao
    //                   tem rede / Quando carrega em 'Publicar' / Entao guarda
    //                   o anuncio como 'por enviar'"
    // Garantia de sucesso (UC01 Cockburn): "Existe um anuncio Ativo com
    // exatamente os dados submetidos."
    // Garantia minima (UC01 Cockburn): "Enquanto o produtor nao submeter dados
    // validos, nenhum anuncio e criado. Os anuncios existentes nao sao alterados."
    method PublicarAnuncio(produtorId: UtilizadorId, temRede: bool)
      returns (ok: bool, erro: ErroAnuncio, anuncioId: Option<AnuncioId>)
      requires Valid()
      modifies this
      ensures Valid()
      // Rejeicao se nao autenticado como produtor.
      ensures !ProdutorAutenticado(produtorId) ==>
        !ok && erro == VerificarProdutorAutenticado(produtorId) &&
        anuncioId == None &&
        anuncios == old(anuncios) && ordemAnuncios == old(ordemAnuncios) &&
        rascunhos == old(rascunhos)
      // Rejeicao se nao existir rascunho ou faltar algum campo obrigatorio
      // ("anuncio so publicado completo").
      ensures (ProdutorAutenticado(produtorId) &&
               (produtorId !in old(rascunhos) ||
                !CamposRascunhoPreenchidos(old(rascunhos)[produtorId]))) ==>
        !ok && erro == RascunhoIncompleto && anuncioId == None &&
        anuncios == old(anuncios) && ordemAnuncios == old(ordemAnuncios) &&
        rascunhos == old(rascunhos)
      // Rejeicao se todos os campos estao preenchidos mas a data limite ja expirou.
      ensures (ProdutorAutenticado(produtorId) &&
               produtorId in old(rascunhos) &&
               CamposRascunhoPreenchidos(old(rascunhos)[produtorId]) &&
               !DataLimiteValida(old(rascunhos)[produtorId].disponivelAte.value, relogioAtual)) ==>
        !ok && erro == DataLimiteInvalida && anuncioId == None &&
        anuncios == old(anuncios) && ordemAnuncios == old(ordemAnuncios) &&
        rascunhos == old(rascunhos)
      // Sucesso: rascunho completo e valido -> cria anuncio com ID fresco e
      // exatamente os dados submetidos no rascunho.
      ensures (ProdutorAutenticado(produtorId) &&
               produtorId in old(rascunhos) &&
               RascunhoCompletoEValido(old(rascunhos)[produtorId], utilizadores[produtorId], relogioAtual)) ==>
        (var r := old(rascunhos)[produtorId];
         var id := old(proximoAnuncioId);
         ok && erro == SemErro &&
         anuncioId == Some(id) &&
         id !in old(anuncios) &&
         id in anuncios &&
         proximoAnuncioId == old(proximoAnuncioId) + 1 &&
         ordemAnuncios == old(ordemAnuncios) + [id] &&
         produtorId !in rascunhos &&
         anuncios[id].id == id &&
         anuncios[id].produtorId == produtorId &&
         anuncios[id].temFoto == r.temFoto &&
         anuncios[id].produto == r.produto.value &&
         anuncios[id].quantidadeInicialKg == r.quantidadeKg.value &&
         anuncios[id].qtdDisponivelKg == r.quantidadeKg.value &&
         anuncios[id].precoCentimos == r.precoCentimos.value &&
         anuncios[id].modoRecolha == r.modoRecolha.value &&
         anuncios[id].localRecolhaPublico == ResolverLocalRecolha(r.modoRecolha.value, utilizadores[produtorId].localQuinta) &&
         anuncios[id].permiteEntrega == r.permiteEntrega &&
         anuncios[id].taxaEntregaCentimos == r.taxaEntregaCentimos &&
         anuncios[id].disponivelAte == r.disponivelAte.value &&
         // Com rede -> Ativo e imediatamente visivel aos compradores proximos (US-01.1).
         (temRede ==>
           anuncios[id].estado == Ativo &&
           AnuncioVisivelACompradores(anuncios[id], relogioAtual)) &&
         // Sem rede -> guardado localmente como PorEnviar, NAO visivel ainda (US-06.1).
         (!temRede ==>
           anuncios[id].estado == PorEnviar &&
           !AnuncioVisivelACompradores(anuncios[id], relogioAtual)))
      // Garantia minima (UC01 Cockburn): anuncios existentes nunca sao alterados.
      ensures forall k :: k in old(anuncios) ==> k in anuncios && anuncios[k] == old(anuncios)[k]
      ensures forall p :: p in old(rascunhos) && p != produtorId ==>
        p in rascunhos && rascunhos[p] == old(rascunhos)[p]
      // Frame conditions: demais repositorios intocados.
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId), None;
      }
      if produtorId !in rascunhos {
        return false, RascunhoIncompleto, None;
      }
      var r := rascunhos[produtorId];
      var u := utilizadores[produtorId];
      if r.produto.None? || r.quantidadeKg.None? || r.precoCentimos.None? ||
         r.modoRecolha.None? || r.disponivelAte.None? {
        return false, RascunhoIncompleto, None;
      }
      if !DataLimiteValida(r.disponivelAte.value, relogioAtual) {
        return false, DataLimiteInvalida, None;
      }
      // Os restantes predicados ja decorrem de Valid() [I6], mas a guarda
      // explicita garante ligacao direta ao predicado RascunhoCompletoEValido.
      if !RascunhoCompletoEValido(r, u, relogioAtual) {
        return false, RascunhoIncompleto, None;
      }

      var id := proximoAnuncioId;
      proximoAnuncioId := proximoAnuncioId + 1;
      var estadoInicial := if temRede then Ativo else PorEnviar;
      var localPublico := ResolverLocalRecolha(r.modoRecolha.value, u.localQuinta);
      var novoAnuncio := Anuncio(
        id,
        produtorId,
        r.temFoto,
        r.produto.value,
        r.quantidadeKg.value,
        r.quantidadeKg.value,
        r.precoCentimos.value,
        localPublico,
        r.modoRecolha.value,
        r.permiteEntrega,
        r.taxaEntregaCentimos,
        r.disponivelAte.value,
        estadoInicial
      );
      anuncios := anuncios[id := novoAnuncio];
      ordemAnuncios := ordemAnuncios + [id];
      rascunhos := rascunhos - {produtorId};
      return true, SemErro, Some(id);
    }

    // ------------------------------------------------------------------------
    // US-06.2 e US-06.3: Sincronizar anuncio guardado sem rede quando volta a rede
    // ------------------------------------------------------------------------
    // Resolve o conflito entre publicacao offline (US-06) e expiracao temporal (US-13.4):
    // - Se o anuncio PorEnviar ainda nao expirou -> passa a Ativo e visivel.
    // - Se ja ultrapassou a dataLimite -> bloqueia publicacao automatica (RascunhoExpirado)
    //   para o produtor decidir se atualiza ou descarta (US-06.3).
    method SincronizarAnuncioOffline(produtorId: UtilizadorId, anuncioId: AnuncioId)
      returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==>
        !ok && erro == VerificarProdutorAutenticado(produtorId) && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId !in old(anuncios) ==>
        !ok && erro == AnuncioInexistente && anuncios == old(anuncios)
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId != produtorId) ==>
        !ok && erro == NaoEProprietario && anuncios == old(anuncios)
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId == produtorId &&
               old(anuncios)[anuncioId].estado != PorEnviar) ==>
        !ok && erro == EstadoAnuncioInvalido && anuncios == old(anuncios)
      // Conflito com expiracao (US-06.3): nao publica automaticamente anuncio expirado!
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId == produtorId &&
               old(anuncios)[anuncioId].estado == PorEnviar &&
               !DataLimiteValida(old(anuncios)[anuncioId].disponivelAte, relogioAtual)) ==>
        !ok && erro == RascunhoExpirado && anuncios == old(anuncios)
      // Sucesso (US-06.2): anuncio PorEnviar dentro da validade passa a Ativo e visivel.
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId == produtorId &&
               old(anuncios)[anuncioId].estado == PorEnviar &&
               DataLimiteValida(old(anuncios)[anuncioId].disponivelAte, relogioAtual)) ==>
        ok && erro == SemErro &&
        anuncioId in anuncios &&
        anuncios[anuncioId] == old(anuncios)[anuncioId].(estado := Ativo) &&
        (anuncios[anuncioId].qtdDisponivelKg > 0 ==>
          AnuncioVisivelACompradores(anuncios[anuncioId], relogioAtual))
      // Frame conditions
      ensures forall k :: k in old(anuncios) && k != anuncioId ==>
        k in anuncios && anuncios[k] == old(anuncios)[k]
      ensures anuncios.Keys == old(anuncios).Keys
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId);
      }
      if anuncioId !in anuncios {
        return false, AnuncioInexistente;
      }
      var a := anuncios[anuncioId];
      if a.produtorId != produtorId {
        return false, NaoEProprietario;
      }
      if a.estado != PorEnviar {
        return false, EstadoAnuncioInvalido;
      }
      if !DataLimiteValida(a.disponivelAte, relogioAtual) {
        return false, RascunhoExpirado;
      }
      anuncios := anuncios[anuncioId := a.(estado := Ativo)];
      return true, SemErro;
    }

    // ------------------------------------------------------------------------
    // US-06.3: Descartar anuncio PorEnviar (ex.: quando expirou antes de haver rede)
    // ------------------------------------------------------------------------
    method DescartarAnuncioOffline(produtorId: UtilizadorId, anuncioId: AnuncioId)
      returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==>
        !ok && erro == VerificarProdutorAutenticado(produtorId) && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId !in old(anuncios) ==>
        !ok && erro == AnuncioInexistente && anuncios == old(anuncios)
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId != produtorId) ==>
        !ok && erro == NaoEProprietario && anuncios == old(anuncios)
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId == produtorId &&
               old(anuncios)[anuncioId].estado != PorEnviar) ==>
        !ok && erro == EstadoAnuncioInvalido && anuncios == old(anuncios)
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId == produtorId &&
               old(anuncios)[anuncioId].estado == PorEnviar) ==>
        ok && erro == SemErro &&
        anuncioId in anuncios &&
        anuncios[anuncioId] == old(anuncios)[anuncioId].(estado := Retirado) &&
        !AnuncioVisivelACompradores(anuncios[anuncioId], relogioAtual)
      // Frame conditions
      ensures forall k :: k in old(anuncios) && k != anuncioId ==>
        k in anuncios && anuncios[k] == old(anuncios)[k]
      ensures anuncios.Keys == old(anuncios).Keys
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId);
      }
      if anuncioId !in anuncios {
        return false, AnuncioInexistente;
      }
      var a := anuncios[anuncioId];
      if a.produtorId != produtorId {
        return false, NaoEProprietario;
      }
      if a.estado != PorEnviar {
        return false, EstadoAnuncioInvalido;
      }
      anuncios := anuncios[anuncioId := a.(estado := Retirado)];
      return true, SemErro;
    }

    // ------------------------------------------------------------------------
    // US-12.2 e US-12.3: Retirar anuncio publicado (resolucao de conflito com encomendas)
    // ------------------------------------------------------------------------
    // Conflito (Tutorial 3, Req. 3 / DDD Inv. 1):
    // Um anuncio Ativo com encomendas Pendente ou Confirmada NAO pode ser retirado
    // sem tratamento previo dessas encomendas.
    method RetirarAnuncio(produtorId: UtilizadorId, anuncioId: AnuncioId)
      returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==>
        !ok && erro == VerificarProdutorAutenticado(produtorId) && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId !in old(anuncios) ==>
        !ok && erro == AnuncioInexistente && anuncios == old(anuncios)
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId != produtorId) ==>
        !ok && erro == NaoEProprietario && anuncios == old(anuncios)
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId == produtorId &&
               old(anuncios)[anuncioId].estado != Ativo) ==>
        !ok && erro == EstadoAnuncioInvalido && anuncios == old(anuncios)
      // US-12.3: encomendas ativas bloqueiam a retirada do anuncio.
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId == produtorId &&
               old(anuncios)[anuncioId].estado == Ativo &&
               old(TemEncomendasAtivas(anuncioId))) ==>
        !ok && erro == EncomendasAtivasExistentes && anuncios == old(anuncios)
      // US-12.2: sem encomendas ativas, o anuncio passa a Retirado e deixa de ser visivel.
      ensures (ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) &&
               old(anuncios)[anuncioId].produtorId == produtorId &&
               old(anuncios)[anuncioId].estado == Ativo &&
               !old(TemEncomendasAtivas(anuncioId))) ==>
        ok && erro == SemErro &&
        anuncioId in anuncios &&
        anuncios[anuncioId] == old(anuncios)[anuncioId].(estado := Retirado) &&
        !AnuncioVisivelACompradores(anuncios[anuncioId], relogioAtual)
      // Frame conditions
      ensures forall k :: k in old(anuncios) && k != anuncioId ==>
        k in anuncios && anuncios[k] == old(anuncios)[k]
      ensures anuncios.Keys == old(anuncios).Keys
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId);
      }
      if anuncioId !in anuncios {
        return false, AnuncioInexistente;
      }
      var a := anuncios[anuncioId];
      if a.produtorId != produtorId {
        return false, NaoEProprietario;
      }
      if a.estado != Ativo {
        return false, EstadoAnuncioInvalido;
      }
      if TemEncomendasAtivas(anuncioId) {
        return false, EncomendasAtivasExistentes;
      }
      anuncios := anuncios[anuncioId := a.(estado := Retirado)];
      return true, SemErro;
    }

    // ------------------------------------------------------------------------
    // US-13.4 / DDD Inv. 2: Avancar relogio e expirar anuncios vencidos (ciclo while)
    // ------------------------------------------------------------------------
    // Demonstra verificacao com invariantes de ciclo e variante de terminacao
    // (decreases), assegurando que apos o avanco do tempo nenhum anuncio Ativo
    // permanece expirado (restabelecendo Valid() [I4]).
    method {:timeLimit 120} AvancarRelogioEExpirar(horas: int)
      requires Valid()
      requires horas >= 0
      modifies this
      ensures Valid()
      ensures relogioAtual == old(relogioAtual) + horas
      ensures anuncios.Keys == old(anuncios).Keys
      ensures ordemAnuncios == old(ordemAnuncios)
      // Todo o anuncio Ativo cuja validade expirou transita para Expirado.
      ensures forall aid :: aid in old(anuncios) ==>
        (if old(anuncios)[aid].estado == Ativo && old(anuncios)[aid].disponivelAte <= relogioAtual
         then anuncios[aid] == old(anuncios)[aid].(estado := Expirado)
         else anuncios[aid] == old(anuncios)[aid])
      // Frame conditions
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
    {
      relogioAtual := relogioAtual + horas;
      var i := 0;
      while i < |ordemAnuncios|
        // Limite do indice do ciclo.
        invariant 0 <= i <= |ordemAnuncios|
        // Condicoes de fronteira do ciclo: apenas `anuncios` muda no corpo do while.
        invariant relogioAtual == old(relogioAtual) + horas
        invariant utilizadores == old(utilizadores)
        invariant sessoesAtivas == old(sessoesAtivas)
        invariant rascunhos == old(rascunhos)
        invariant encomendas == old(encomendas)
        invariant avaliacoes == old(avaliacoes)
        invariant negociacoes == old(negociacoes)
        invariant proximoAnuncioId == old(proximoAnuncioId)
        invariant proximaEncomendaId == old(proximaEncomendaId)
        invariant proximaAvaliacaoId == old(proximaAvaliacaoId)
        invariant proximaNegociacaoId == old(proximaNegociacaoId)
        // O dominio do mapa anuncios e a sequencia ordemAnuncios nao mudam.
        invariant anuncios.Keys == old(anuncios).Keys
        invariant ordemAnuncios == old(ordemAnuncios)
        // Prefixo ja processado [0..i): anuncios vencidos passaram a Expirado.
        invariant forall k :: 0 <= k < i ==>
          var aid := ordemAnuncios[k];
          if old(anuncios)[aid].estado == Ativo && old(anuncios)[aid].disponivelAte <= relogioAtual
          then anuncios[aid] == old(anuncios)[aid].(estado := Expirado)
          else anuncios[aid] == old(anuncios)[aid]
        // Sufixo ainda por processar [i..|ordemAnuncios|): intacto face a old(anuncios).
        invariant forall k :: i <= k < |ordemAnuncios| ==>
          anuncios[ordemAnuncios[k]] == old(anuncios)[ordemAnuncios[k]]
        // Metrica de terminacao: o numero de anuncios por inspecionar decresce estritamente.
        decreases |ordemAnuncios| - i
      {
        var aid := ordemAnuncios[i];
        var a := anuncios[aid];
        if a.estado == Ativo && a.disponivelAte <= relogioAtual {
          anuncios := anuncios[aid := a.(estado := Expirado)];
        }
        i := i + 1;
      }
      // Ajuda o verificador a ligar a quantificacao por indice (ordemAnuncios)
      // a quantificacao sobre chaves do mapa (anuncios.Keys), usando [I5].
      assert forall aid :: aid in old(anuncios) ==>
        exists k :: 0 <= k < |ordemAnuncios| && ordemAnuncios[k] == aid;
    }

    // ------------------------------------------------------------------------
    // Consulta verificada (US-01.1 / US-13.4): Listar anuncios visiveis a compradores
    // ------------------------------------------------------------------------
    // Percorre ordemAnuncios com ciclo while verificado, garantindo completude
    // e correcao da lista visivel aos compradores proximos.
    method ListarAnunciosVisiveis() returns (visiveis: seq<AnuncioId>)
      requires Valid()
      ensures forall id :: id in visiveis ==>
        id in anuncios && AnuncioVisivelACompradores(anuncios[id], relogioAtual)
      ensures forall id :: id in anuncios && AnuncioVisivelACompradores(anuncios[id], relogioAtual) ==>
        id in visiveis
    {
      visiveis := [];
      var i := 0;
      while i < |ordemAnuncios|
        invariant 0 <= i <= |ordemAnuncios|
        // Todo o ID incluido em visiveis e valido e esta visivel aos compradores.
        invariant forall id :: id in visiveis ==>
          id in anuncios && AnuncioVisivelACompradores(anuncios[id], relogioAtual)
        // Todo o anuncio visivel no prefixo [0..i) ja foi incluido em visiveis.
        invariant forall k :: 0 <= k < i && AnuncioVisivelACompradores(anuncios[ordemAnuncios[k]], relogioAtual) ==>
          ordemAnuncios[k] in visiveis
        decreases |ordemAnuncios| - i
      {
        var aid := ordemAnuncios[i];
        if AnuncioVisivelACompradores(anuncios[aid], relogioAtual) {
          visiveis := visiveis + [aid];
        }
        i := i + 1;
      }
      // Liga a cobertura de ordemAnuncios (via [I5]) a todas as chaves de anuncios.
      assert forall id :: id in anuncios ==>
        exists k :: 0 <= k < |ordemAnuncios| && ordemAnuncios[k] == id;
    }

    // ========================================================================
    // 5. PONTOS DE EXTENSAO NO MODELO PARTILHADO (SIMAO — UC10 / JOAO — UC15)
    // ========================================================================
    // Os tipos, campos de estado (`avaliacoes`, `negociacoes`, `encomendas`,
    // `utilizadores`) e invariantes [I2], [I7], [I8] e [I9] de `Valid()` ja
    // estao preparados nesta classe centralizada para receber:
    //   - UC10 (Simao): RegistarAvaliacao(...) atualizando `avaliacoes` e
    //     `somaEstrelas`/`totalAvaliacoes` em `utilizadores`, preservando [I2] e [I8].
    //   - UC15 (Joao): proposta, contraproposta, aceitacao, rejeicao,
    //     retirada pelo comprador e encomenda com o preco aceite.

    // ========================================================================
    // 5a. UC10 — AVALIAR (SIMAO CARVALHO)
    //     Contratos (requires/ensures/frame) + Implementacao Verificada
    // ========================================================================
    // Cenarios BDD cobertos (D2, UC10-avaliar.md): fluxo principal (produtor),
    // avaliar o transportador, produtor avalia o comprador, desistir antes de
    // submeter, encomenda nao entregue, avaliacao sem nota.
    // Fora do modelo (omissao deliberada): avaliar a frescura do produto
    // (extensao 2b), pois o modelo base so representa estrelas entre pessoas.

    // Ja existe uma avaliacao do mesmo avaliador ao mesmo avaliado nesta encomenda?
    predicate JaAvaliou(eid: EncomendaId, avaliadorId: UtilizadorId, avaliadoId: UtilizadorId)
      reads this
    {
      exists avid :: avid in avaliacoes &&
        avaliacoes[avid].encomendaId == eid &&
        avaliacoes[avid].avaliadorId == avaliadorId &&
        avaliacoes[avid].avaliadoId == avaliadoId
    }

    // Diagnostico unico e ordenado de UC10: devolve o primeiro motivo pelo qual
    // a avaliacao seria recusada, ou AvOk se pode ser registada. Usado nos
    // contratos de RegistarAvaliacao para especificar todos os cenarios de excecao.
    function DiagnosticoAvaliacao(
      avaliadorId: UtilizadorId,
      avaliadoId: UtilizadorId,
      eid: EncomendaId,
      nota: int
    ): ErroAvaliacao
      reads this
    {
      if avaliadorId !in sessoesAtivas then AvSessaoNaoIniciada
      else if eid !in encomendas then AvEncomendaInexistente
      else if encomendas[eid].estado != Entregue then AvEncomendaNaoEntregue
      else if !ParticipouNaEncomenda(avaliadorId, encomendas[eid]) ||
              !ParticipouNaEncomenda(avaliadoId, encomendas[eid]) then AvNaoParticipante
      else if avaliadorId == avaliadoId then AvAutoAvaliacao
      else if !NotaEstrelasValida(nota) then AvNotaInvalida
      else if JaAvaliou(eid, avaliadorId, avaliadoId) then AvDuplicada
      else AvOk
    }

    // ------------------------------------------------------------------------
    // Auxiliares de ciclo de vida da encomenda (apoio a UC10: so se avalia
    // depois de a encomenda estar Entregue).
    // ------------------------------------------------------------------------

    // Atribui um transportador a uma encomenda ainda ativa (Contexto do BDD:
    // "encomenda da Teresa ao Antonio, entregue pelo Rui").
    method AtribuirTransportador(eid: EncomendaId, tid: UtilizadorId)
      requires Valid()
      requires eid in encomendas && EncomendaAtiva(encomendas[eid])
      requires encomendas[eid].transportadorId.None?
      requires tid in utilizadores && utilizadores[tid].papel == Transporte
      modifies this
      ensures Valid()
      ensures encomendas == old(encomendas)[eid := old(encomendas)[eid].(transportadorId := Some(tid))]
      // Frame conditions
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      ensures proximaEncomendaId == old(proximaEncomendaId)
      ensures proximaAvaliacaoId == old(proximaAvaliacaoId)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      encomendas := encomendas[eid := encomendas[eid].(transportadorId := Some(tid))];
    }

    // Pendente -> Confirmada.
    method MarcarEncomendaConfirmada(eid: EncomendaId)
      requires Valid()
      requires eid in encomendas && encomendas[eid].estado == Pendente
      modifies this
      ensures Valid()
      ensures encomendas == old(encomendas)[eid := old(encomendas)[eid].(estado := Confirmada)]
      // Frame conditions
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      ensures proximaEncomendaId == old(proximaEncomendaId)
      ensures proximaAvaliacaoId == old(proximaAvaliacaoId)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      encomendas := encomendas[eid := encomendas[eid].(estado := Confirmada)];
    }

    // Confirmada -> Entregue (pre-condicao de qualquer avaliacao, [I8]).
    method MarcarEncomendaEntregue(eid: EncomendaId)
      requires Valid()
      requires eid in encomendas && encomendas[eid].estado == Confirmada
      modifies this
      ensures Valid()
      ensures encomendas == old(encomendas)[eid := old(encomendas)[eid].(estado := Entregue)]
      // Frame conditions
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      ensures proximaEncomendaId == old(proximaEncomendaId)
      ensures proximaAvaliacaoId == old(proximaAvaliacaoId)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      encomendas := encomendas[eid := encomendas[eid].(estado := Entregue)];
    }

    // ------------------------------------------------------------------------
    // UC10 — Registar uma avaliacao (fluxo principal e variantes de ator)
    // ------------------------------------------------------------------------
    // Cenario 1 (BDD): "Quando a Teresa escolhe a encomenda e o participante
    //   'Antonio' / E da a nota de 5 estrelas ... / E submete a avaliacao /
    //   Entao a avaliacao fica registada, associada ao Antonio, a Teresa e a
    //   encomenda / E a media publica de estrelas do Antonio e atualizada"
    // Cenarios 2 e 3 (BDD): mesmo metodo com avaliado Rui (transportador) ou
    //   com o Antonio (produtor) a avaliar a Teresa (comprador).
    // Cenario 6 (BDD): "encomenda Confirmada -> a aplicacao nao deixa" -> AvEncomendaNaoEntregue.
    // Cenario 7 (BDD): "sem nota de 1 a 5 estrelas -> pede nota" -> AvNotaInvalida.
    // Cenario 5 (BDD): desistir antes de submeter = nao chamar o metodo; nada muda.
    // Garantia minima: se for recusada, NENHUM estado e alterado.
    // Garantia de sucesso: exatamente uma avaliacao nova e a media do avaliado
    // atualizada (somaEstrelas += nota, totalAvaliacoes += 1), preservando [I2] e [I8].
    method {:timeLimit 120} RegistarAvaliacao(
      avaliadorId: UtilizadorId,
      avaliadoId: UtilizadorId,
      eid: EncomendaId,
      nota: int,
      comentario: string
    ) returns (ok: bool, erro: ErroAvaliacao, avaliacaoId: Option<AvaliacaoId>)
      requires Valid()
      modifies this
      ensures Valid()
      // Rejeicao: estado inalterado.
      ensures old(DiagnosticoAvaliacao(avaliadorId, avaliadoId, eid, nota)) != AvOk ==>
        !ok && erro == old(DiagnosticoAvaliacao(avaliadorId, avaliadoId, eid, nota)) &&
        avaliacaoId == None &&
        avaliacoes == old(avaliacoes) && utilizadores == old(utilizadores) &&
        proximaAvaliacaoId == old(proximaAvaliacaoId)
      // Sucesso: nova avaliacao com ID fresco e media do avaliado atualizada.
      ensures old(DiagnosticoAvaliacao(avaliadorId, avaliadoId, eid, nota)) == AvOk ==>
        ok && erro == AvOk &&
        avaliacaoId == Some(old(proximaAvaliacaoId)) &&
        proximaAvaliacaoId == old(proximaAvaliacaoId) + 1 &&
        avaliacoes == old(avaliacoes)[old(proximaAvaliacaoId) :=
          Avaliacao(old(proximaAvaliacaoId), eid, avaliadorId, avaliadoId, nota, comentario)] &&
        avaliadoId in old(utilizadores) &&
        utilizadores == old(utilizadores)[avaliadoId :=
          old(utilizadores)[avaliadoId].(
            somaEstrelas := old(utilizadores)[avaliadoId].somaEstrelas + nota,
            totalAvaliacoes := old(utilizadores)[avaliadoId].totalAvaliacoes + 1)]
      // Frame conditions: UC10 nunca altera anuncios, rascunhos, encomendas,
      // negociacoes, sessoes nem o relogio.
      ensures relogioAtual == old(relogioAtual)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      ensures proximaEncomendaId == old(proximaEncomendaId)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      var diag := DiagnosticoAvaliacao(avaliadorId, avaliadoId, eid, nota);
      if diag != AvOk {
        return false, diag, None;
      }
      var avid := proximaAvaliacaoId;
      var u := utilizadores[avaliadoId];
      utilizadores := utilizadores[avaliadoId := u.(
        somaEstrelas := u.somaEstrelas + nota,
        totalAvaliacoes := u.totalAvaliacoes + 1)];
      avaliacoes := avaliacoes[avid := Avaliacao(avid, eid, avaliadorId, avaliadoId, nota, comentario)];
      proximaAvaliacaoId := proximaAvaliacaoId + 1;
      return true, AvOk, Some(avid);
    }

    // ========================================================================
    // 5b. UC15 — NEGOCIAR PRECO (JOAO NETO)
    //     Contratos (requires/ensures/frame) + Implementacao Verificada
    // ========================================================================
    // Cenarios BDD cobertos (D2, UC15-negociar-preco.md): fluxo principal
    // (preco aceite), contraproposta, preco rejeitado e preco invalido.
    // Padrao comum a todas as operacoes: uma funcao Diagnostico* devolve o
    // primeiro motivo de recusa (ou NgOk). Os contratos usam-na para descrever
    // todos os erros de uma so vez, e a garantia minima e sempre a mesma: se
    // for recusada, a operacao nao altera negociacoes, encomendas nem stock.

    // WHAT: existe uma negociacao em curso (Aberta ou Contraproposta) entre
    //       este comprador e este anuncio?
    // WHY:  regra US-28 / invariante [I9]: no maximo uma negociacao aberta por
    //       par (anuncio, comprador), para o preco acordado nunca ser ambiguo.
    predicate JaExisteNegociacaoAberta(aid: AnuncioId, compradorId: UtilizadorId)
      reads this
    {
      exists nid :: nid in negociacoes &&
        negociacoes[nid].anuncioId == aid &&
        negociacoes[nid].compradorId == compradorId &&
        NegociacaoAberta(negociacoes[nid])
    }

    // WHAT: primeiro motivo pelo qual uma proposta inicial seria recusada, ou NgOk.
    // WHY:  Cenario 4 BDD ("preco negativo -> preco tem de ser >= 0") e regras de
    //       US-28: so um comprador com sessao propoe, sobre um anuncio visivel, um
    //       preco valido e diferente do anunciado, sem outra negociacao aberta.
    function DiagnosticoPropostaPreco(
      compradorId: UtilizadorId, aid: AnuncioId, preco: Centimos
    ): ErroNegociacao
      reads this
    {
      if compradorId !in sessoesAtivas then NgSessaoNaoIniciada
      else if compradorId !in utilizadores ||
              utilizadores[compradorId].papel != Comprador then NgUtilizadorNaoComprador
      else if aid !in anuncios then NgAnuncioInexistente
      else if !AnuncioVisivelACompradores(anuncios[aid], relogioAtual) then NgAnuncioIndisponivel
      else if !PrecoValido(preco) then NgPrecoInvalido
      else if preco == anuncios[aid].precoCentimos then NgPrecoIgualAoAnuncio
      else if JaExisteNegociacaoAberta(aid, compradorId) then NgJaExisteNegociacaoAberta
      else NgOk
    }

    // WHAT: primeiro motivo pelo qual uma contraproposta seria recusada, ou NgOk.
    // WHY:  Cenario 2 BDD ("o Antonio responde com 1,10 EUR"): so um participante,
    //       na sua vez (nao foi o ultimo a propor), com preco valido e diferente do
    //       atual, pode responder a uma negociacao aberta.
    function DiagnosticoContraproposta(
      uid: UtilizadorId, nid: NegociacaoId, preco: Centimos
    ): ErroNegociacao
      reads this
    {
      if uid !in sessoesAtivas then NgSessaoNaoIniciada
      else if nid !in negociacoes then NgNegociacaoInexistente
      else if !NegociacaoAberta(negociacoes[nid]) then NgNegociacaoFechada
      else if uid != negociacoes[nid].compradorId &&
              uid != negociacoes[nid].produtorId then NgNaoParticipante
      else if uid == negociacoes[nid].ultimoProponenteId then NgNaoEOTurno
      else if !PrecoValido(preco) then NgPrecoInvalido
      else if preco == negociacoes[nid].precoPropostoCentimos then NgPrecoIgualAoAtual
      else NgOk
    }

    // WHAT: primeiro motivo pelo qual aceitar seria recusado, ou NgOk.
    // WHY:  Cenario 1 BDD ("o Antonio aceita a proposta"): so o participante oposto
    //       ao ultimo proponente aceita; ninguem aceita a propria proposta.
    function DiagnosticoAceitarProposta(uid: UtilizadorId, nid: NegociacaoId): ErroNegociacao
      reads this
    {
      if uid !in sessoesAtivas then NgSessaoNaoIniciada
      else if nid !in negociacoes then NgNegociacaoInexistente
      else if !NegociacaoAberta(negociacoes[nid]) then NgNegociacaoFechada
      else if uid != negociacoes[nid].compradorId &&
              uid != negociacoes[nid].produtorId then NgNaoParticipante
      else if uid == negociacoes[nid].ultimoProponenteId then NgNaoEOTurno
      else NgOk
    }

    // WHAT: primeiro motivo pelo qual rejeitar seria recusado, ou NgOk.
    // WHY:  Cenario 3 BDD ("o Antonio rejeita a proposta"): so o produtor da
    //       negociacao rejeita, e so quando a ultima proposta foi do comprador.
    function DiagnosticoRejeitarProposta(
      produtorId: UtilizadorId, nid: NegociacaoId
    ): ErroNegociacao
      reads this
    {
      if produtorId !in sessoesAtivas then NgSessaoNaoIniciada
      else if nid !in negociacoes then NgNegociacaoInexistente
      else if produtorId != negociacoes[nid].produtorId then NgUtilizadorNaoProdutor
      else if !NegociacaoAberta(negociacoes[nid]) then NgNegociacaoFechada
      else if negociacoes[nid].ultimoProponenteId != negociacoes[nid].compradorId then NgNaoEOTurno
      else NgOk
    }

    // WHAT: primeiro motivo pelo qual desistir seria recusado, ou NgOk.
    // WHY:  Cenario 2 BDD ("a Teresa pode ... desistir"): so o comprador da
    //       negociacao desiste, na sua vez. Desistir (Retirada) e distinto de o
    //       produtor rejeitar (Rejeitada).
    function DiagnosticoRetirarProposta(
      compradorId: UtilizadorId, nid: NegociacaoId
    ): ErroNegociacao
      reads this
    {
      if compradorId !in sessoesAtivas then NgSessaoNaoIniciada
      else if nid !in negociacoes then NgNegociacaoInexistente
      else if compradorId != negociacoes[nid].compradorId then NgNaoParticipante
      else if !NegociacaoAberta(negociacoes[nid]) then NgNegociacaoFechada
      else if negociacoes[nid].ultimoProponenteId != negociacoes[nid].produtorId then NgNaoEOTurno
      else NgOk
    }

    // WHAT: primeiro motivo pelo qual a encomenda ao preco acordado seria recusada,
    //       ou NgOk.
    // WHY:  Cenario 1 BDD ("o preco da encomenda fica 1,00 EUR"): so uma negociacao
    //       Aceite gera encomenda, e o anuncio tem de continuar visivel e com stock.
    //       Conflito com UC01: se o anuncio expirou ou foi retirado depois do aceite,
    //       devolve NgAnuncioIndisponivel.
    function DiagnosticoEncomendaNegociada(
      compradorId: UtilizadorId, nid: NegociacaoId, qtdKg: int
    ): ErroNegociacao
      reads this
    {
      if compradorId !in sessoesAtivas then NgSessaoNaoIniciada
      else if compradorId !in utilizadores ||
              utilizadores[compradorId].papel != Comprador then NgUtilizadorNaoComprador
      else if nid !in negociacoes then NgNegociacaoInexistente
      else if negociacoes[nid].compradorId != compradorId then NgNaoParticipante
      else if negociacoes[nid].estado != Aceite then NgNegociacaoNaoAceite
      else if negociacoes[nid].anuncioId !in anuncios then NgAnuncioIndisponivel
      else if !AnuncioVisivelACompradores(
        anuncios[negociacoes[nid].anuncioId], relogioAtual) then NgAnuncioIndisponivel
      else if !QuantidadeValida(qtdKg) then NgQuantidadeInvalida
      else if qtdKg > anuncios[negociacoes[nid].anuncioId].qtdDisponivelKg then NgStockInsuficiente
      else NgOk
    }

    // WHAT: a Teresa propoe um preco diferente do anunciado; cria a negociacao no
    //       estado Aberta, com ID fresco e a Teresa como ultima proponente.
    // WHY:  Cenario 1 BDD ("Quando a Teresa propoe 1,00 EUR por kg") e Cenario 4
    //       (preco negativo recusado). Recusada: nenhuma negociacao e criada.
    method ProporPreco(compradorId: UtilizadorId, aid: AnuncioId, preco: Centimos)
      returns (ok: bool, erro: ErroNegociacao, nidOpt: Option<NegociacaoId>)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoPropostaPreco(compradorId, aid, preco)) != NgOk ==>
        !ok && erro == old(DiagnosticoPropostaPreco(compradorId, aid, preco))
      ensures !ok ==> (erro != NgOk && nidOpt == None &&
        negociacoes == old(negociacoes) &&
        proximaNegociacaoId == old(proximaNegociacaoId))
      ensures old(DiagnosticoPropostaPreco(compradorId, aid, preco)) == NgOk ==>
        ok && erro == NgOk && nidOpt == Some(old(proximaNegociacaoId))
      ensures ok ==> (aid in old(anuncios) &&
        erro == NgOk && nidOpt == Some(old(proximaNegociacaoId)) &&
        proximaNegociacaoId == old(proximaNegociacaoId) + 1 &&
        negociacoes == old(negociacoes)[old(proximaNegociacaoId) :=
          Negociacao(old(proximaNegociacaoId), aid, compradorId,
            old(anuncios)[aid].produtorId, old(anuncios)[aid].precoCentimos,
            preco, compradorId, Aberta)])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      ensures proximaEncomendaId == old(proximaEncomendaId)
      ensures proximaAvaliacaoId == old(proximaAvaliacaoId)
    {
      var diag := DiagnosticoPropostaPreco(compradorId, aid, preco);
      if diag != NgOk {
        return false, diag, None;
      }
      nidOpt := Some(proximaNegociacaoId);
      negociacoes := negociacoes[proximaNegociacaoId :=
        Negociacao(proximaNegociacaoId, aid, compradorId,
          anuncios[aid].produtorId, anuncios[aid].precoCentimos,
          preco, compradorId, Aberta)];
      proximaNegociacaoId := proximaNegociacaoId + 1;
      return true, NgOk, nidOpt;
    }

    // WHAT: o outro participante responde com um novo preco; a negociacao passa a
    //       Contraproposta e o autor passa a ser o ultimo proponente.
    // WHY:  Cenario 2 BDD ("o Antonio responde com 1,10 EUR por kg"). A alternancia
    //       de turnos impede que alguem negoceie consigo proprio.
    method EnviarContraproposta(uid: UtilizadorId, nid: NegociacaoId, preco: Centimos)
      returns (ok: bool, erro: ErroNegociacao)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoContraproposta(uid, nid, preco)) != NgOk ==>
        !ok && erro == old(DiagnosticoContraproposta(uid, nid, preco))
      ensures !ok ==> (erro != NgOk && negociacoes == old(negociacoes))
      ensures old(DiagnosticoContraproposta(uid, nid, preco)) == NgOk ==> ok && erro == NgOk
      ensures ok ==> (nid in old(negociacoes) &&
        erro == NgOk &&
        negociacoes == old(negociacoes)[nid :=
          old(negociacoes)[nid].(
            precoPropostoCentimos := preco,
            ultimoProponenteId := uid,
            estado := Contraproposta)])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      var diag := DiagnosticoContraproposta(uid, nid, preco);
      if diag != NgOk {
        return false, diag;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(
        precoPropostoCentimos := preco,
        ultimoProponenteId := uid,
        estado := Contraproposta)];
      return true, NgOk;
    }

    // WHAT: o participante oposto ao ultimo proponente aceita; a negociacao passa
    //       a Aceite e o preco proposto fica fixo.
    // WHY:  Cenario 1 BDD ("o Antonio aceita a proposta / a negociacao passa a
    //       Aceite"). Aceitar nao cria a encomenda: isso e CriarEncomendaNegociada.
    method AceitarProposta(uid: UtilizadorId, nid: NegociacaoId)
      returns (ok: bool, erro: ErroNegociacao)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoAceitarProposta(uid, nid)) != NgOk ==>
        !ok && erro == old(DiagnosticoAceitarProposta(uid, nid))
      ensures !ok ==> (erro != NgOk && negociacoes == old(negociacoes))
      ensures old(DiagnosticoAceitarProposta(uid, nid)) == NgOk ==> ok && erro == NgOk
      ensures ok ==> (nid in old(negociacoes) &&
        erro == NgOk &&
        negociacoes == old(negociacoes)[nid := old(negociacoes)[nid].(estado := Aceite)])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      var diag := DiagnosticoAceitarProposta(uid, nid);
      if diag != NgOk {
        return false, diag;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(estado := Aceite)];
      return true, NgOk;
    }

    // WHAT: o produtor rejeita a proposta do comprador; a negociacao passa a
    //       Rejeitada e deixa de estar aberta.
    // WHY:  Cenario 3 BDD ("o Antonio rejeita a proposta"). O anuncio nao e alterado,
    //       por isso a Teresa continua a poder encomendar ao preco anunciado.
    method RejeitarProposta(produtorId: UtilizadorId, nid: NegociacaoId)
      returns (ok: bool, erro: ErroNegociacao)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoRejeitarProposta(produtorId, nid)) != NgOk ==>
        !ok && erro == old(DiagnosticoRejeitarProposta(produtorId, nid))
      ensures !ok ==> (erro != NgOk && negociacoes == old(negociacoes))
      ensures old(DiagnosticoRejeitarProposta(produtorId, nid)) == NgOk ==> ok && erro == NgOk
      ensures ok ==> (nid in old(negociacoes) &&
        erro == NgOk &&
        negociacoes == old(negociacoes)[nid := old(negociacoes)[nid].(estado := Rejeitada)])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      var diag := DiagnosticoRejeitarProposta(produtorId, nid);
      if diag != NgOk {
        return false, diag;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(estado := Rejeitada)];
      return true, NgOk;
    }

    // WHAT: o comprador desiste da negociacao; o estado passa a Retirada.
    // WHY:  Cenario 2 BDD ("a Teresa pode ... desistir"). Fecha a negociacao e liberta
    //       o par (anuncio, comprador) para uma nova proposta ([I9]).
    method RetirarProposta(compradorId: UtilizadorId, nid: NegociacaoId)
      returns (ok: bool, erro: ErroNegociacao)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoRetirarProposta(compradorId, nid)) != NgOk ==>
        !ok && erro == old(DiagnosticoRetirarProposta(compradorId, nid))
      ensures !ok ==> (erro != NgOk && negociacoes == old(negociacoes))
      ensures old(DiagnosticoRetirarProposta(compradorId, nid)) == NgOk ==> ok && erro == NgOk
      ensures ok ==> (nid in old(negociacoes) &&
        erro == NgOk &&
        negociacoes == old(negociacoes)[nid := old(negociacoes)[nid].(estado := Retirada)])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      var diag := DiagnosticoRetirarProposta(compradorId, nid);
      if diag != NgOk {
        return false, diag;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(estado := Retirada)];
      return true, NgOk;
    }

    // WHAT: converte uma negociacao Aceite numa encomenda Pendente ao preco acordado,
    //       reserva o stock e fecha a negociacao como Encomendada.
    // WHY:  Cenario 1 BDD ("o preco da encomenda da Teresa fica 1,00 EUR por kg").
    //       O estado Encomendada impede que o mesmo acordo gere duas encomendas.
    method {:timeLimit 120} CriarEncomendaNegociada(
      compradorId: UtilizadorId, nid: NegociacaoId, qtdKg: int
    ) returns (
      ok: bool,
      erro: ErroNegociacao,
      eidOpt: Option<EncomendaId>,
      precoAcordadoOpt: Option<Centimos>
    )
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoEncomendaNegociada(compradorId, nid, qtdKg)) != NgOk ==>
        !ok && erro == old(DiagnosticoEncomendaNegociada(compradorId, nid, qtdKg))
      ensures !ok ==> (erro != NgOk && eidOpt == None && precoAcordadoOpt == None &&
        encomendas == old(encomendas) && anuncios == old(anuncios) &&
        negociacoes == old(negociacoes) &&
        proximaEncomendaId == old(proximaEncomendaId))
      ensures ok ==> (erro == NgOk && eidOpt == Some(old(proximaEncomendaId)) &&
        proximaEncomendaId == old(proximaEncomendaId) + 1 &&
        precoAcordadoOpt.Some?)
      ensures ok && eidOpt.Some? ==> eidOpt.value in encomendas
      ensures ok && eidOpt.Some? && eidOpt.value in encomendas ==>
        encomendas[eidOpt.value].precoAcordadoCentimos == precoAcordadoOpt.value
      ensures ok && eidOpt.Some? && eidOpt.value in encomendas ==>
        encomendas[eidOpt.value].qtdReservadaKg == qtdKg
      ensures (ok && nid in old(negociacoes) && eidOpt.Some? &&
        eidOpt.value in encomendas) ==>
        encomendas[eidOpt.value].anuncioId == old(negociacoes)[nid].anuncioId
      ensures ok ==> nid in old(negociacoes)
      ensures (ok && nid in old(negociacoes)) ==>
        negociacoes == old(negociacoes)[nid :=
          old(negociacoes)[nid].(estado := Encomendada)]
      ensures (ok && nid in old(negociacoes)) ==>
        precoAcordadoOpt == Some(old(negociacoes)[nid].precoPropostoCentimos)
      ensures (ok && eidOpt.Some? && eidOpt.value in encomendas &&
        encomendas[eidOpt.value].anuncioId in old(anuncios) &&
        encomendas[eidOpt.value].anuncioId in anuncios) ==>
        anuncios[encomendas[eidOpt.value].anuncioId].qtdDisponivelKg ==
          old(anuncios)[encomendas[eidOpt.value].anuncioId].qtdDisponivelKg - qtdKg
      ensures ok ==> nid in negociacoes
      ensures ok && nid in negociacoes ==> negociacoes[nid].estado == Encomendada
      ensures old(DiagnosticoEncomendaNegociada(compradorId, nid, qtdKg)) == NgOk ==>
        ok && erro == NgOk
      ensures ok && nid in negociacoes ==>
        precoAcordadoOpt == Some(negociacoes[nid].precoPropostoCentimos)
      // A encomenda nasce Pendente, do comprador e do produtor da negociacao,
      // sem transportador (como qualquer encomenda criada por UC08).
      ensures (ok && nid in old(negociacoes) && eidOpt.Some?) ==>
        eidOpt.value in encomendas &&
        encomendas[eidOpt.value].compradorId == compradorId &&
        encomendas[eidOpt.value].produtorId == old(negociacoes)[nid].produtorId &&
        encomendas[eidOpt.value].transportadorId == None &&
        encomendas[eidOpt.value].estado == Pendente
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures avaliacoes == old(avaliacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      ensures proximaAvaliacaoId == old(proximaAvaliacaoId)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
    {
      var diag := DiagnosticoEncomendaNegociada(compradorId, nid, qtdKg);
      if diag != NgOk {
        return false, diag, None, None;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(estado := Encomendada)];
      assert Valid();
      var eid := CriarEncomendaPendente(
        compradorId, n.anuncioId, qtdKg, n.precoPropostoCentimos);
      return true, NgOk, Some(eid), Some(n.precoPropostoCentimos);
    }
  }

  // ==========================================================================
  // 6. CENARIOS EXECUTAVEIS BDD COM ASSERTS (UC01)
  // ==========================================================================
  // Requisito 5 do Tutorial 3: um metodo por cenario escrito em Given/When/Then,
  // com cada Then verificado por assert, incluindo contrapartes negativas,
  // ordens alternativas de passos e cenarios de conflito.

  // Cenario 1 (BDD — Fluxo principal): publicar um anuncio com fotografia
  method {:timeLimit 60} Test_Cenario1_FluxoPrincipal_PublicarComFotografia()
  {
    // Given: Antonio e um produtor registado com sessao iniciada (UC14)
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale, Coimbra");
    sys.IniciarSessao("antonio");
    // Given: tirou fotografia e a aplicacao sugeriu "laranjas" e "12 kg" (UC02)
    var okFoto, errFoto := sys.AplicarSugestaoFoto("antonio", Sugestao("laranjas", 12));
    assert okFoto && errFoto == SemErro;

    // When: confirma produto e quantidade, define preco 1,20 EUR/kg,
    //       escolhe "Na minha quinta" e "Disponivel ate amanha" (+24h = 34),
    //       e carrega em "Publicar" (com rede)
    var okConf, errConf := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 12);
    var okPreco, errPreco := sys.DefinirPreco("antonio", 120);
    var okRec, errRec := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    var okPub, errPub, idOpt := sys.PublicarAnuncio("antonio", true);

    // Then: o anuncio fica Ativo, completo, com exatamente os dados submetidos
    //       e visivel aos compradores proximos
    assert okConf && errConf == SemErro;
    assert okPreco && errPreco == SemErro;
    assert okRec && errRec == SemErro;
    assert okPub && errPub == SemErro && idOpt.Some?;
    var id := idOpt.value;
    assert id in sys.anuncios;
    assert sys.anuncios[id].estado == Ativo;
    assert sys.anuncios[id].produto == "laranjas";
    assert sys.anuncios[id].qtdDisponivelKg == 12;
    assert sys.anuncios[id].precoCentimos == 120;
    assert sys.anuncios[id].localRecolhaPublico == "Quinta do Vale, Coimbra";
    assert sys.anuncios[id].disponivelAte == 34;
    assert AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);
    var visiveis := sys.ListarAnunciosVisiveis();
    assert id in visiveis;
  }

  // Cenario 2 (BDD — Fluxo alternativo US-02): corrigir o produto e quantidade sugeridos
  method {:timeLimit 60} Test_Cenario2_Alternativo_CorrigirProdutoSugerido()
  {
    // Given: Antonio tem sessao iniciada e a aplicacao sugeriu "limoes" e 5 kg
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.IniciarSessao("antonio");
    var okFoto, _ := sys.AplicarSugestaoFoto("antonio", Sugestao("limoes", 5));
    assert okFoto;

    // When: Antonio altera o produto para "laranjas" e a quantidade para 12 kg e publica
    var okCorr, errCorr := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 12);
    var okPreco, _ := sys.DefinirPreco("antonio", 120);
    var okRec, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    var okPub, _, idOpt := sys.PublicarAnuncio("antonio", true);

    // Then: o anuncio passa a mostrar "laranjas" e "12 kg" (mantendo temFoto == true)
    assert okCorr && errCorr == SemErro;
    assert okPreco && okRec && okPub && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert a.temFoto == true;
    assert a.produto == "laranjas";
    assert a.qtdDisponivelKg == 12;
  }

  // Cenario 3 (BDD — Excecao US-01.2 / Extensao 1a UC01): fotografia sem utilidade
  // preserva os dados ja preenchidos e permite indicar produto/quantidade a mao
  method {:timeLimit 120} Test_Cenario3_Excecao_FotografiaSemUtilidade()
  {
    // Given: Antonio tem sessao iniciada e ja tinha preenchido preco e recolha
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.IniciarSessao("antonio");
    var okPreco, _ := sys.DefinirPreco("antonio", 150);
    var okRec, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    assert okPreco && okRec;

    // When: submete uma fotografia desfocada que o UC02 nao identifica (SemSugestao)
    var okFoto, errFoto := sys.AplicarSugestaoFoto("antonio", SemSugestao);

    // Then: aplicacao recusa a sugestao, nao cria anuncio e MANTEM o que ja preencheu
    assert !okFoto && errFoto == FotografiaSemUtilidade;
    assert |sys.anuncios| == 0;
    assert "antonio" in sys.rascunhos;
    assert sys.rascunhos["antonio"].precoCentimos == Some(150);
    assert sys.rascunhos["antonio"].disponivelAte == Some(34);

    // When (recuperacao US-01.2): Antonio indica o produto e quantidade a mao e publica
    var okManual, errManual := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "macas", 8);
    var okPub, errPub, idOpt := sys.PublicarAnuncio("antonio", true);

    // Then: o anuncio e publicado com os dados manuais e os dados anteriormente preenchidos
    assert okManual && errManual == SemErro;
    assert okPub && errPub == SemErro && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert a.produto == "macas" && a.qtdDisponivelKg == 8 && a.precoCentimos == 150;
  }

  // Cenario 4 (BDD — Excecao US-02.2): quantidade invalida (zero ou negativa)
  method {:timeLimit 120} Test_Cenario4_Excecao_QuantidadeInvalida()
  {
    // Given: Antonio tem sessao iniciada
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.IniciarSessao("antonio");
    var okPreco, _ := sys.DefinirPreco("antonio", 120);
    var okRec, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    assert okPreco && okRec;

    // When: tenta continuar com quantidade 0 ou negativa
    var okZero, errZero := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 0);
    var okNeg, errNeg := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", -3);
    // Tenta publicar mesmo sem quantidade valida preenchida
    var okPub, errPub, idOpt := sys.PublicarAnuncio("antonio", true);

    // Then: aplicacao exige quantidade > 0, nao avanca e nenhum anuncio e criado
    assert !okZero && errZero == QuantidadeInvalida;
    assert !okNeg && errNeg == QuantidadeInvalida;
    assert !okPub && errPub == RascunhoIncompleto && idOpt == None;
    assert |sys.anuncios| == 0;
  }

  // Cenario 5 (BDD — Excecao US-03.3): preco invalido (negativo)
  method Test_Cenario5_Excecao_PrecoInvalido()
  {
    // Given: Antonio tem sessao iniciada e ja indicou produto, quantidade e recolha
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.IniciarSessao("antonio");
    var okProd, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 10);
    var okRec, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    assert okProd && okRec;

    // When: escreve um preco negativo (-50 centimos) e tenta publicar
    var okPreco, errPreco := sys.DefinirPreco("antonio", -50);
    var okPub, errPub, idOpt := sys.PublicarAnuncio("antonio", true);

    // Then: aplicacao rejeita preco negativo e nao cria anuncio incompleto
    assert !okPreco && errPreco == PrecoInvalido;
    assert !okPub && errPub == RascunhoIncompleto && idOpt == None;
    assert |sys.anuncios| == 0;
  }

  // Cenario 6 (BDD — Fluxo alternativo US-03.2): oferecer o produto (0,00 EUR)
  method Test_Cenario6_Alternativo_OferecerProdutoGratuito()
  {
    // Given: Antonio tem sessao iniciada e prefere oferecer a fruta
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.IniciarSessao("antonio");
    var okProd, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "figos", 4);

    // When: indica o preco 0,00 EUR (0 centimos), define recolha e publica
    var okPreco, errPreco := sys.DefinirPreco("antonio", 0);
    var okRec, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 20);
    var okPub, errPub, idOpt := sys.PublicarAnuncio("antonio", true);

    // Then: o anuncio e publicado como oferta gratuita (preco == 0) e fica visivel
    assert okProd && okPreco && errPreco == SemErro;
    assert okRec && okPub && errPub == SemErro && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert EOfertaGratuita(a.precoCentimos);
    assert AnuncioVisivelACompradores(a, sys.relogioAtual);
  }

  // Cenario 7 (BDD — Excecao US-06.1 & US-06.2): publicar sem rede e sincronizar depois
  method {:timeLimit 120} Test_Cenario7_Excecao_PublicarSemRedeESincronizar()
  {
    // Given: Antonio preencheu o anuncio na horta mas o telemovel nao tem rede
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.IniciarSessao("antonio");
    var ok1, _ := sys.AplicarSugestaoFoto("antonio", Sugestao("laranjas", 12));
    var ok2, _ := sys.DefinirPreco("antonio", 120);
    var ok3, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    assert ok1 && ok2 && ok3;

    // When: carrega em "Publicar" sem rede (temRede == false)
    var okPub, errPub, idOpt := sys.PublicarAnuncio("antonio", false);

    // Then: aplicacao guarda o anuncio como PorEnviar e NAO o mostra ainda a compradores
    assert okPub && errPub == SemErro && idOpt.Some?;
    var id := idOpt.value;
    assert sys.anuncios[id].estado == PorEnviar;
    assert !AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);

    // When (US-06.2): 2 horas depois volta a ter rede (hora 12 < 34) e sincroniza
    sys.AvancarRelogioEExpirar(2);
    var okSync, errSync := sys.SincronizarAnuncioOffline("antonio", id);

    // Then: o anuncio passa a Ativo e fica visivel aos compradores proximos
    assert okSync && errSync == SemErro;
    assert sys.anuncios[id].estado == Ativo;
    assert AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);
  }

  // Cenario 8 (Conflito US-06.3 vs US-13.4): anuncio offline expira antes de haver rede
  method Test_Cenario8_Conflito_OfflineExpiradoDescartado()
  {
    // Given: Antonio guardou um anuncio sem rede com validade ate a hora 20
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.IniciarSessao("antonio");
    var ok1, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "morangos", 3);
    var ok2, _ := sys.DefinirPreco("antonio", 250);
    var ok3, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 20);
    var okPub, _, idOpt := sys.PublicarAnuncio("antonio", false);
    assert ok1 && ok2 && ok3 && okPub && idOpt.Some?;
    var id := idOpt.value;

    // When: passam 15 horas (relogio == 25 > 20) e a aplicacao tenta sincronizar
    sys.AvancarRelogioEExpirar(15);
    var okSync, errSync := sys.SincronizarAnuncioOffline("antonio", id);

    // Then: a sincronizacao automatica e recusada (RascunhoExpirado) e o anuncio
    //       nunca fica visivel; Antonio opta por descarta-lo
    assert !okSync && errSync == RascunhoExpirado;
    assert sys.anuncios[id].estado == PorEnviar;
    assert !AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);

    var okDesc, errDesc := sys.DescartarAnuncioOffline("antonio", id);
    assert okDesc && errDesc == SemErro;
    assert sys.anuncios[id].estado == Retirado;
  }

  // Cenario 9 (US-04.2 e US-04.3): ponto de encontro (privacidade) e entrega com taxa
  method {:timeLimit 120} Test_Cenario9_PontoDeEncontroEEntregaComTaxa()
  {
    // Given: Antonio nao quer expor a morada exata da quinta e oferece entrega a 3,00 EUR
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Rua Secreta da Quinta, 42");
    sys.IniciarSessao("antonio");
    var ok1, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "tomates", 6);
    var ok2, _ := sys.DefinirPreco("antonio", 180);

    // Negativo: taxa negativa e ponto de encontro vazio sao recusados
    var okBadLoc, errBadLoc := sys.DefinirRecolhaEValidade("antonio", PontoEncontro(""), true, 300, 34);
    var okBadTax, errBadTax := sys.DefinirRecolhaEValidade("antonio", PontoEncontro("Largo da Igreja"), true, -100, 34);
    assert !okBadLoc && errBadLoc == LocalRecolhaInvalido;
    assert !okBadTax && errBadTax == TaxaEntregaInvalida;

    // When: escolhe PontoEncontro("Largo da Igreja") e entrega com taxa 300 centimos
    var okRec, errRec := sys.DefinirRecolhaEValidade("antonio", PontoEncontro("Largo da Igreja"), true, 300, 34);
    var okPub, errPub, idOpt := sys.PublicarAnuncio("antonio", true);

    // Then: o anuncio mostra "Largo da Igreja" (e NAO a morada da quinta) + entrega 3,00 EUR
    assert ok1 && ok2 && okRec && errRec == SemErro;
    assert okPub && errPub == SemErro && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert a.localRecolhaPublico == "Largo da Igreja";
    assert a.localRecolhaPublico != "Rua Secreta da Quinta, 42";
    assert a.permiteEntrega && a.taxaEntregaCentimos == 300;
  }

  // Cenario 10 (Requisito 3 do Tutorial 3): ordem alternativa dos passos When
  // (definir recolha e preco ANTES de indicar produto e quantidade)
  method Test_Cenario10_OrdemAlternativaPassosWhen()
  {
    // Given: Antonio tem sessao iniciada e vai preencher os passos por ordem alternativa
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.IniciarSessao("antonio");

    // When: executa os passos pela ordem inversa: Recolha -> Preco -> Produto/Qtd -> Publicar
    var okRec, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    var okPreco, _ := sys.DefinirPreco("antonio", 120);
    var okProd, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 12);
    var okPub, errPub, idOpt := sys.PublicarAnuncio("antonio", true);

    // Then: o anuncio publicado tem exatamente os mesmos dados validos que na ordem canonica
    assert okRec && okPreco && okProd && okPub && errPub == SemErro && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert a.estado == Ativo && a.produto == "laranjas" && a.qtdDisponivelKg == 12 &&
           a.precoCentimos == 120 && a.disponivelAte == 34;
    assert AnuncioVisivelACompradores(a, sys.relogioAtual);
  }

  // Cenario 11a (Conflito US-12.3): nao e possivel retirar anuncio com encomenda ativa
  method {:timeLimit 120} Test_Cenario11a_Conflito_RetirarAnuncioComEncomendaAtiva()
  {
    // Given: Antonio publica um anuncio e Teresa cria uma encomenda pendente de 3 kg
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.RegistarUtilizador("teresa", "Teresa", Comprador, "");
    sys.IniciarSessao("antonio");
    sys.IniciarSessao("teresa");

    var _, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 12);
    var _, _ := sys.DefinirPreco("antonio", 120);
    var _, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    var okP1, _, id1Opt := sys.PublicarAnuncio("antonio", true);
    assert okP1 && id1Opt.Some?;
    var id1 := id1Opt.value;

    var eid := sys.CriarEncomendaPendente("teresa", id1, 3, 120);
    assert eid in sys.encomendas && sys.anuncios[id1].qtdDisponivelKg == 9;

    // When: Antonio tenta retirar o anuncio que tem uma encomenda ativa
    var okRet1, errRet1 := sys.RetirarAnuncio("antonio", id1);

    // Then: a retirada e bloqueada (EncomendasAtivasExistentes) e o anuncio permanece Ativo
    assert !okRet1 && errRet1 == EncomendasAtivasExistentes;
    assert sys.anuncios[id1].estado == Ativo;
  }

  // Cenario 11b (US-12.2 + Garantia Minima UC01): criar segundo anuncio preserva
  // anuncios existentes, e retirar anuncio sem encomendas passa-o a Retirado
  method {:timeLimit 120} Test_Cenario11b_RetirarAnuncioSemEncomendas_E_GarantiaMinima()
  {
    // Given: Antonio publica dois anuncios sem encomendas
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.IniciarSessao("antonio");

    var _, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 12);
    var _, _ := sys.DefinirPreco("antonio", 120);
    var _, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    var okP1, _, id1Opt := sys.PublicarAnuncio("antonio", true);
    assert okP1 && id1Opt.Some?;
    var id1 := id1Opt.value;

    var _, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "limoes", 5);
    var _, _ := sys.DefinirPreco("antonio", 100);
    var _, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    var okP2, _, id2Opt := sys.PublicarAnuncio("antonio", true);
    assert okP2 && id2Opt.Some?;
    var id2 := id2Opt.value;

    // Then (Garantia minima UC01): publicar o anuncio 2 nao alterou o anuncio 1
    assert id1 != id2;
    assert sys.anuncios[id1].produto == "laranjas" && sys.anuncios[id1].qtdDisponivelKg == 12;

    // When: Antonio retira o anuncio 2 (nao tem encomendas)
    var okRet2, errRet2 := sys.RetirarAnuncio("antonio", id2);

    // Then: anuncio 2 passa a Retirado e deixa de ser visivel; anuncio 1 permanece Ativo
    assert okRet2 && errRet2 == SemErro;
    assert sys.anuncios[id2].estado == Retirado;
    assert !AnuncioVisivelACompradores(sys.anuncios[id2], sys.relogioAtual);
    assert sys.anuncios[id1].estado == Ativo;
  }

  // Cenario 12 (Negativos de seguranca e expiracao): sem sessao (UC14), papel Comprador,
  // data limite expirada e avanco do relogio (US-13.4)
  method {:timeLimit 120} Test_Cenario12_Negativos_SessaoPapelEExpiracao()
  {
    // Given: Antonio (Produtor, sem sessao) e Teresa (Comprador, com sessao)
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.RegistarUtilizador("teresa", "Teresa", Comprador, "");
    sys.IniciarSessao("teresa");

    // When: Antonio tenta anunciar sem iniciar sessao; Teresa (Comprador) tenta anunciar
    var okSemSessao, errSemSessao := sys.DefinirPreco("antonio", 100);
    var okPapel, errPapel := sys.DefinirPreco("teresa", 100);

    // Then: ambos sao recusados sem criar nenhum anuncio
    assert !okSemSessao && errSemSessao == SessaoNaoIniciada;
    assert !okPapel && errPapel == UtilizadorNaoProdutor;

    // When: Antonio inicia sessao, tenta data limite no passado (<= 10), depois publica ate hora 20
    sys.IniciarSessao("antonio");
    var okDataBad, errDataBad := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 10);
    assert !okDataBad && errDataBad == DataLimiteInvalida;

    var _, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "peras", 7);
    var _, _ := sys.DefinirPreco("antonio", 130);
    var _, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 20);
    var okPub, _, idOpt := sys.PublicarAnuncio("antonio", true);
    assert okPub && idOpt.Some?;
    var id := idOpt.value;

    // When: o tempo avanca 10 horas (relogio == 20 == disponivelAte)
    sys.AvancarRelogioEExpirar(10);

    // Then: o anuncio transita automaticamente para Expirado e desaparece da lista visivel
    assert sys.anuncios[id].estado == Expirado;
    assert !AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);
    var visiveis := sys.ListarAnunciosVisiveis();
    assert id !in visiveis;
  }

  // Cenario 13 (Negativos de autorizacao, produto vazio e terminar sessao):
  // garante que outro produtor nao pode retirar anuncios alheios, que produto
  // vazio e recusado e que terminar sessao volta a bloquear operacoes (UC14)
  method {:timeLimit 120} Test_Cenario13_Seguranca_AutorizacaoProdutoVazioESessao()
  {
    // Given: dois produtores autenticados (Antonio e Manuel); Antonio publica um anuncio
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.RegistarUtilizador("manuel", "Manuel", Produtor, "Quinta da Serra");
    sys.IniciarSessao("antonio");
    sys.IniciarSessao("manuel");

    // Negativo: nome de produto vazio e recusado com ProdutoInvalido
    var okVazio, errVazio := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "", 5);
    assert !okVazio && errVazio == ProdutoInvalido;

    var _, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 8);
    var _, _ := sys.DefinirPreco("antonio", 100);
    var _, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    var okPub, _, idOpt := sys.PublicarAnuncio("antonio", true);
    assert okPub && idOpt.Some?;
    var id := idOpt.value;

    // When: Manuel tenta retirar o anuncio que pertence a Antonio
    var okAlheio, errAlheio := sys.RetirarAnuncio("manuel", id);
    // Then: rejeitado com NaoEProprietario e anuncio de Antonio permanece Ativo
    assert !okAlheio && errAlheio == NaoEProprietario;
    assert sys.anuncios[id].estado == Ativo;

    // When: Antonio termina sessao e tenta definir novo preco
    sys.TerminarSessao("antonio");
    var okPosLogout, errPosLogout := sys.DefinirPreco("antonio", 90);
    // Then: operacao bloqueada por falta de sessao (UC14)
    assert !okPosLogout && errPosLogout == SessaoNaoIniciada;
  }

  // ==========================================================================
  // 6b. CENARIOS EXECUTAVEIS BDD COM ASSERTS (UC15 NEGOCIAR + UC10 AVALIAR)
  // ==========================================================================

  // Contexto BDD de UC15: "Dado que a Teresa e o Antonio tem sessao iniciada
  // E que existe um anuncio 'Ativo' de 'laranjas' do Antonio a '1,20 EUR por kg'".
  // O anuncio tem 12 kg e esta disponivel ate a hora 34 (relogio na hora 10).
  method {:timeLimit 120} PrepararContextoUC15() returns (sys: WasteMeNot, aid: AnuncioId)
    ensures fresh(sys) && sys.Valid()
    ensures aid in sys.anuncios && sys.anuncios[aid].estado == Ativo
    ensures sys.anuncios[aid].precoCentimos == 120
    ensures sys.anuncios[aid].produtorId == "antonio"
    ensures sys.anuncios[aid].qtdDisponivelKg == 12
    ensures sys.anuncios[aid].disponivelAte == 34 && sys.relogioAtual == 10
    ensures aid in sys.anuncios &&
      AnuncioVisivelACompradores(sys.anuncios[aid], sys.relogioAtual)
    ensures "antonio" in sys.utilizadores && "teresa" in sys.utilizadores &&
      sys.utilizadores["antonio"].papel == Produtor &&
      sys.utilizadores["teresa"].papel == Comprador
    ensures "joao" !in sys.utilizadores
    ensures "antonio" in sys.sessoesAtivas && "teresa" in sys.sessoesAtivas
    ensures sys.negociacoes == map[]
    ensures sys.encomendas == map[]
  {
    sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.RegistarUtilizador("teresa", "Teresa", Comprador, "");
    sys.IniciarSessao("antonio");
    sys.IniciarSessao("teresa");
    var _, _ := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 12);
    var _, _ := sys.DefinirPreco("antonio", 120);
    var _, _ := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    var ok, _, aidOpt := sys.PublicarAnuncio("antonio", true);
    assert ok && aidOpt.Some?;
    aid := aidOpt.value;
  }

  // Contexto comum aos testes de encomenda negociada: a Teresa propos 1,00 EUR,
  // o Antonio contrapropos 1,10 EUR e a Teresa aceitou.
  method {:timeLimit 120} PrepararNegociacaoAceiteUC15()
    returns (sys: WasteMeNot, nid: NegociacaoId)
    ensures fresh(sys) && sys.Valid()
    ensures nid in sys.negociacoes &&
      sys.negociacoes[nid].estado == Aceite &&
      sys.negociacoes[nid].precoPropostoCentimos == 110 &&
      sys.negociacoes[nid].compradorId == "teresa" &&
      sys.negociacoes[nid].anuncioId in sys.anuncios &&
      sys.anuncios[sys.negociacoes[nid].anuncioId].qtdDisponivelKg == 12 &&
      AnuncioVisivelACompradores(
        sys.anuncios[sys.negociacoes[nid].anuncioId], sys.relogioAtual)
    ensures "teresa" in sys.utilizadores &&
      sys.utilizadores["teresa"].papel == Comprador &&
      "teresa" in sys.sessoesAtivas
    ensures "joao" !in sys.utilizadores
    ensures sys.encomendas == map[]
  {
    var aid: AnuncioId;
    sys, aid := PrepararContextoUC15();
    var okP, errP, nidOpt := sys.ProporPreco("teresa", aid, 100);
    assert okP && errP == NgOk && nidOpt.Some?;
    nid := nidOpt.value;
    var okC, errC := sys.EnviarContraproposta("antonio", nid, 110);
    assert okC && errC == NgOk;
    var okA, errA := sys.AceitarProposta("teresa", nid);
    assert okA && errA == NgOk;
  }

  // Cenarios 1 e 2 (BDD — contraproposta aceite e encomenda ao preco acordado)
  method {:timeLimit 120} Test_UC15_FluxoPrincipal_AceitarContrapropostaEEncomendar()
  {
    // Given: a Teresa propos 1,00 EUR, o Antonio respondeu 1,10 EUR e a Teresa aceitou
    var sys, nid := PrepararNegociacaoAceiteUC15();
    var aid := sys.negociacoes[nid].anuncioId;
    var stockInicial := sys.anuncios[aid].qtdDisponivelKg;

    // When: a Teresa encomenda 2 kg ao preco acordado
    var okE, errE, eidOpt, agreedPriceOpt := sys.CriarEncomendaNegociada("teresa", nid, 2);

    // Then: a encomenda fica com o preco aceite (1,10 EUR), reserva 2 kg do stock
    // e a negociacao fecha como Encomendada
    assert okE;
    assert errE == NgOk;
    assert eidOpt.Some?;
    assert agreedPriceOpt == Some(110);
    var eid := eidOpt.value;
    assert eid in sys.encomendas;
    assert sys.encomendas[eid].precoAcordadoCentimos == 110;
    assert sys.encomendas[eid].qtdReservadaKg == 2;
    assert sys.encomendas[eid].anuncioId == aid;
    assert sys.anuncios[aid].qtdDisponivelKg == stockInicial - 2;
    assert sys.negociacoes[nid].estado == Encomendada;
    assert sys.Valid();
  }

  // Garantia minima de UC15: o mesmo acordo nao gera duas encomendas
  method {:timeLimit 120} Test_UC15_EncomendaNegociadaDuplicadaNaoAlteraEstado()
  {
    // Given: a negociacao aceite ja foi convertida numa encomenda
    var sys, nid := PrepararNegociacaoAceiteUC15();
    var okE, _, eidOpt, _ := sys.CriarEncomendaNegociada("teresa", nid, 2);
    assert okE && eidOpt.Some?;
    var oldEncomendas := sys.encomendas;
    var aid := sys.negociacoes[nid].anuncioId;
    var oldStock := sys.anuncios[aid].qtdDisponivelKg;
    assert sys.negociacoes[nid].estado == Encomendada;
    assert sys.DiagnosticoEncomendaNegociada("teresa", nid, 1) == NgNegociacaoNaoAceite;

    // When: a Teresa tenta encomendar outra vez com o mesmo acordo
    var okDup, errDup, dupEid, dupPrice := sys.CriarEncomendaNegociada("teresa", nid, 1);

    // Then: e recusado e nem as encomendas nem o stock mudam
    assert !okDup;
    assert errDup == NgNegociacaoNaoAceite;
    assert dupEid == None && dupPrice == None;
    assert sys.encomendas == oldEncomendas;
    assert sys.anuncios[aid].qtdDisponivelKg == oldStock;
    assert sys.Valid();
  }

  // Cenario 2 (BDD — contraproposta): "a Teresa pode aceitar, propor outro preco ou desistir"
  // (aqui propoe outro preco e o Antonio aceita)
  method Test_UC15_ContrapropostaDoComprador()
  {
    // Given: a Teresa propos 1,00 EUR
    var sys, aid := PrepararContextoUC15();
    var _, _, nidOpt := sys.ProporPreco("teresa", aid, 100);
    assert nidOpt.Some?;
    var nid := nidOpt.value;

    // When: o Antonio responde com 1,10 EUR e a Teresa contrapropoe 1,05 EUR
    var okP, errP := sys.EnviarContraproposta("antonio", nid, 110);
    var okC, errC := sys.EnviarContraproposta("teresa", nid, 105);

    // Then: a negociacao fica em Contraproposta, com 1,05 EUR proposto pela Teresa
    assert okP && errP == NgOk && okC && errC == NgOk;
    assert sys.negociacoes[nid].ultimoProponenteId == "teresa";
    assert sys.negociacoes[nid].precoPropostoCentimos == 105;

    // When / Then: o Antonio aceita e a negociacao passa a Aceite
    var okA, errA := sys.AceitarProposta("antonio", nid);
    assert okA && errA == NgOk && sys.negociacoes[nid].estado == Aceite;
  }

  // Cenario 3 (BDD — preco rejeitado)
  method Test_UC15_RejeitarMantemEncomendaAoPrecoListado()
  {
    // Given: a Teresa propos 1,00 EUR
    var sys, aid := PrepararContextoUC15();
    var _, _, nidOpt := sys.ProporPreco("teresa", aid, 100);
    assert nidOpt.Some?;

    // When: o Antonio rejeita a proposta
    var okR, errR := sys.RejeitarProposta("antonio", nidOpt.value);

    // Then: a negociacao passa a Rejeitada
    assert okR && errR == NgOk;
    assert sys.negociacoes[nidOpt.value].estado == Rejeitada;

    // And: a Teresa continua a poder encomendar a 1,20 EUR por kg
    var eid := sys.CriarEncomendaPendente("teresa", aid, 1, 120);
    assert sys.encomendas[eid].precoAcordadoCentimos == sys.anuncios[aid].precoCentimos;
    assert sys.Valid();
  }

  // Cenario 2 (BDD — contraproposta): "a Teresa pode ... desistir"
  method Test_UC15_DesistenciaDoComprador()
  {
    // Given: a Teresa propos 1,00 EUR e o Antonio respondeu 1,10 EUR
    var sys, aid := PrepararContextoUC15();
    var _, _, nidOpt := sys.ProporPreco("teresa", aid, 100);
    assert nidOpt.Some?;
    var nid := nidOpt.value;
    var okC, errC := sys.EnviarContraproposta("antonio", nid, 110);
    assert okC && errC == NgOk;

    // When: a Teresa desiste
    var okR, errR := sys.RetirarProposta("teresa", nid);

    // Then: a negociacao passa a Retirada e deixa de estar aberta
    assert okR && errR == NgOk;
    assert sys.negociacoes[nid].estado == Retirada;
    assert !NegociacaoAberta(sys.negociacoes[nid]);
    assert sys.Valid();
  }

  // Cenario 4 (BDD — preco invalido) + regras de US-28: preco igual ao anunciado,
  // proposta duplicada, turno e sessao (UC14)
  method Test_UC15_ValidacaoDePrecoTurnoESessao()
  {
    // Given: o contexto de UC15, sem negociacoes
    var sys, aid := PrepararContextoUC15();
    var proximaIdInicial := sys.proximaNegociacaoId;

    // When: a Teresa propoe um preco negativo
    var okNeg, errNeg, _ := sys.ProporPreco("teresa", aid, -1);
    // Then: o preco tem de ser >= 0 e nenhuma negociacao e criada
    assert !okNeg && errNeg == NgPrecoInvalido;
    assert sys.negociacoes == map[];
    assert sys.proximaNegociacaoId == proximaIdInicial;

    // When: a Teresa propoe o proprio preco anunciado (1,20 EUR)
    var okSame, errSame, _ := sys.ProporPreco("teresa", aid, 120);
    // Then: nao ha nada a negociar e nenhuma negociacao e criada
    assert !okSame && errSame == NgPrecoIgualAoAnuncio;
    assert sys.negociacoes == map[];
    assert sys.proximaNegociacaoId == proximaIdInicial;

    // Given: a Teresa propos 1,00 EUR
    var okP, _, nidOpt := sys.ProporPreco("teresa", aid, 100);
    assert okP && nidOpt.Some?;
    var nid := nidOpt.value;

    // When: propoe outra vez e tenta responder a si propria
    var okDup, errDup, _ := sys.ProporPreco("teresa", aid, 90);
    var okTurn, errTurn := sys.EnviarContraproposta("teresa", nid, 95);
    // Then: so pode haver uma negociacao aberta, e nao e a vez da Teresa
    assert !okDup && errDup == NgJaExisteNegociacaoAberta;
    assert !okTurn && errTurn == NgNaoEOTurno;

    // When: a Teresa termina a sessao e tenta propor
    sys.TerminarSessao("teresa");
    var okSession, errSession, _ := sys.ProporPreco("teresa", aid, 90);
    // Then: e recusado e a negociacao existente nao muda
    assert !okSession && errSession == NgSessaoNaoIniciada;
    assert sys.negociacoes[nid].estado == Aberta;
    assert sys.Valid();
  }

  // Regras de autorizacao de UC15: so compradores propoem, so o produtor da
  // negociacao rejeita, e quem nao participa nao pode responder
  method {:timeLimit 120} Test_UC15_Negativos_PapelEParticipante()
  {
    // Given: o contexto de UC15
    var sys, aid := PrepararContextoUC15();

    // When: o Antonio (produtor) tenta propor um preco ao seu proprio anuncio
    var okPapel, errPapel, _ := sys.ProporPreco("antonio", aid, 100);
    // Then: so um comprador pode propor
    assert !okPapel && errPapel == NgUtilizadorNaoComprador;
    assert sys.negociacoes == map[];

    // Given: a Teresa propos 1,00 EUR
    var okP, _, nidOpt := sys.ProporPreco("teresa", aid, 100);
    assert okP && nidOpt.Some?;
    var nid := nidOpt.value;

    // When: a Teresa (compradora) tenta rejeitar a negociacao
    var okRej, errRej := sys.RejeitarProposta("teresa", nid);
    // Then: so o produtor da negociacao pode rejeitar
    assert !okRej && errRej == NgUtilizadorNaoProdutor;

    // When: o Joao, comprador que nao participa, tenta responder
    sys.RegistarUtilizador("joao", "Joao", Comprador, "");
    sys.IniciarSessao("joao");
    var okNP, errNP := sys.EnviarContraproposta("joao", nid, 95);
    // Then: e recusado e a negociacao continua igual
    assert !okNP && errNP == NgNaoParticipante;
    assert sys.negociacoes[nid].estado == Aberta;
    assert sys.negociacoes[nid].precoPropostoCentimos == 100;
  }

  // Regras da encomenda negociada: quantidade valida, stock suficiente e so o
  // comprador da negociacao encomenda (com fronteira: encomendar todo o stock)
  method {:timeLimit 120} Test_UC15_Negativos_QuantidadeStockEParticipante()
  {
    // Given: uma negociacao aceite a 1,10 EUR sobre um anuncio com 12 kg
    var sys, nid := PrepararNegociacaoAceiteUC15();
    var aid := sys.negociacoes[nid].anuncioId;

    // When: a Teresa tenta encomendar 0 kg e depois 13 kg
    var ok0, err0, _, _ := sys.CriarEncomendaNegociada("teresa", nid, 0);
    var ok13, err13, _, _ := sys.CriarEncomendaNegociada("teresa", nid, 13);
    // Then: a quantidade tem de ser > 0 e nao pode exceder o stock
    assert !ok0 && err0 == NgQuantidadeInvalida;
    assert !ok13 && err13 == NgStockInsuficiente;

    // When: o Joao, que nao negociou, tenta encomendar com este acordo
    sys.RegistarUtilizador("joao", "Joao", Comprador, "");
    sys.IniciarSessao("joao");
    var okJ, errJ, _, _ := sys.CriarEncomendaNegociada("joao", nid, 1);
    // Then: so o comprador da negociacao pode encomendar
    assert !okJ && errJ == NgNaoParticipante;
    assert sys.encomendas == map[];
    assert sys.negociacoes[nid].estado == Aceite;

    // When / Then: a Teresa encomenda exatamente os 12 kg disponiveis
    var okT, errT, _, _ := sys.CriarEncomendaNegociada("teresa", nid, 12);
    assert okT && errT == NgOk;
    assert sys.anuncios[aid].qtdDisponivelKg == 0;
  }

  // Conflito UC01 <-> UC15: o anuncio expira (US-13.4) depois de o preco ser aceite
  method {:timeLimit 120} Test_UC15_Conflito_AnuncioExpiraAposAceite()
  {
    // Given: a Teresa propos 1,00 EUR e o Antonio aceitou
    var sys, aid := PrepararContextoUC15();
    var okP, _, nidOpt := sys.ProporPreco("teresa", aid, 100);
    assert okP && nidOpt.Some?;
    var nid := nidOpt.value;
    var okA, errA := sys.AceitarProposta("antonio", nid);
    assert okA && errA == NgOk;

    // When: passam 30 horas (relogio 40 > disponivelAte 34) e a Teresa tenta encomendar
    sys.AvancarRelogioEExpirar(30);
    assert sys.anuncios[aid].estado == Expirado;
    var okE, errE, eidOpt, _ := sys.CriarEncomendaNegociada("teresa", nid, 2);

    // Then: a encomenda e recusada porque o anuncio ja nao esta disponivel,
    // e o acordo continua Aceite sem criar encomenda nem reservar stock
    assert !okE && errE == NgAnuncioIndisponivel && eidOpt == None;
    assert sys.encomendas == map[];
    assert sys.negociacoes[nid].estado == Aceite;
    assert sys.anuncios[aid].qtdDisponivelKg == 12;
  }

  // Conflito UC01 <-> UC15: o produtor retira o anuncio (US-12) depois do aceite
  method {:timeLimit 120} Test_UC15_Conflito_AnuncioRetiradoAposAceite()
  {
    // Given: a Teresa propos 1,00 EUR e o Antonio aceitou
    var sys, aid := PrepararContextoUC15();
    var okP, _, nidOpt := sys.ProporPreco("teresa", aid, 100);
    assert okP && nidOpt.Some?;
    var nid := nidOpt.value;
    var okA, errA := sys.AceitarProposta("antonio", nid);
    assert okA && errA == NgOk;

    // When: o Antonio retira o anuncio (ainda nao ha encomendas) e a Teresa tenta encomendar
    assert sys.ProdutorAutenticado("antonio");
    assert !sys.TemEncomendasAtivas(aid);
    var okR, errR := sys.RetirarAnuncio("antonio", aid);
    assert okR && errR == SemErro;
    var okE, errE, eidOpt, _ := sys.CriarEncomendaNegociada("teresa", nid, 2);

    // Then: a encomenda e recusada e nada muda
    assert !okE && errE == NgAnuncioIndisponivel && eidOpt == None;
    assert sys.encomendas == map[];
    assert sys.negociacoes[nid].estado == Aceite;
  }

  // Parte 1 do cenario integrado (UC01 + UC15): o Antonio publica 12 kg de
  // laranjas a 1,20 EUR/kg, a Teresa propoe 1,00 EUR/kg, o Antonio aceita e a
  // Teresa encomenda 3 kg ao preco acordado. Fica num metodo proprio para o
  // verificador provar cada parte em separado (sem isto excede o tempo).
  method {:timeLimit 200} PrepararEncomendaNegociadaIntegracao()
    returns (sys: WasteMeNot, aid: AnuncioId, nid: NegociacaoId, eid: EncomendaId)
    ensures fresh(sys) && sys.Valid()
    ensures aid in sys.anuncios && sys.anuncios[aid].qtdDisponivelKg == 9
    ensures nid in sys.negociacoes && sys.negociacoes[nid].estado == Encomendada
    ensures eid in sys.encomendas
    ensures sys.encomendas[eid].precoAcordadoCentimos == 100
    ensures sys.encomendas[eid].compradorId == "teresa" &&
      sys.encomendas[eid].produtorId == "antonio" &&
      sys.encomendas[eid].transportadorId == None &&
      sys.encomendas[eid].estado == Pendente
    ensures "antonio" in sys.utilizadores && "teresa" in sys.utilizadores && "rui" in sys.utilizadores
    ensures sys.utilizadores["rui"].papel == Transporte
    ensures sys.utilizadores["antonio"].somaEstrelas == 0 && sys.utilizadores["antonio"].totalAvaliacoes == 0
    ensures sys.utilizadores["teresa"].somaEstrelas == 0 && sys.utilizadores["teresa"].totalAvaliacoes == 0
    ensures "antonio" in sys.sessoesAtivas && "teresa" in sys.sessoesAtivas
    ensures sys.avaliacoes == map[]
  {
    // Given: Antonio, Teresa e Rui registados e com sessao iniciada
    sys := PrepararUtilizadoresUC10();

    // When (UC01): o Antonio publica 12 kg de laranjas a 1,20 EUR/kg
    var okProduto, erroProduto := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 12);
    assert okProduto && erroProduto == SemErro;
    var okPreco, erroPreco := sys.DefinirPreco("antonio", 120);
    assert okPreco && erroPreco == SemErro;
    assert sys.ProdutorAutenticado("antonio");
    assert ModoRecolhaValido(NaQuinta, sys.utilizadores["antonio"].localQuinta);
    assert TaxaEntregaValida(false, 0);
    assert DataLimiteValida(34, sys.relogioAtual);
    var okRecolha, erroRecolha := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    assert okRecolha && erroRecolha == SemErro;
    var okPub, _, aidOpt := sys.PublicarAnuncio("antonio", true);
    // Then (UC01): o anuncio fica Ativo e visivel aos compradores
    assert okPub && aidOpt.Some?;
    aid := aidOpt.value;
    assert AnuncioVisivelACompradores(sys.anuncios[aid], sys.relogioAtual);

    // When (UC15): a Teresa propoe 1,00 EUR/kg, o Antonio aceita e a Teresa encomenda 3 kg
    var okProp, erroProp, nidOpt := sys.ProporPreco("teresa", aid, 100);
    assert okProp && erroProp == NgOk && nidOpt.Some?;
    nid := nidOpt.value;
    var okAce, erroAce := sys.AceitarProposta("antonio", nid);
    assert okAce && erroAce == NgOk;
    var okEnc, erroEnc, eidOpt, precoOpt := sys.CriarEncomendaNegociada("teresa", nid, 3);
    assert okEnc && erroEnc == NgOk && eidOpt.Some?;
    eid := eidOpt.value;

    // Then (UC15): a encomenda fica ao preco acordado e o stock baixa 3 kg
    assert precoOpt == Some(100);
  }

  // ==========================================================================
  // 6c. CENARIO INTEGRADO UC01 -> UC15 -> UC10 (interacao entre funcionalidades)
  // ==========================================================================
  // Tutorial 3, Requisito 3: as tres funcionalidades partilham o mesmo modelo.
  // Este cenario percorre a cadeia completa e prova que funcionam em sequencia
  // mantendo Valid(): o Antonio publica (UC01), a Teresa propoe 1,00 EUR e o
  // Antonio aceita (UC15, fluxo principal), a encomenda e entregue pelo Rui e
  // a Teresa e o Antonio avaliam-se (UC10, fluxo principal e cenario 3).
  method {:timeLimit 200} Test_Integracao_PublicarNegociarEncomendarEAvaliar()
  {
    // Given (UC01 + UC15): anuncio publicado, preco de 1,00 EUR aceite e 3 kg encomendados
    var sys, aid, nid, eid := PrepararEncomendaNegociadaIntegracao();
    assert sys.encomendas[eid].precoAcordadoCentimos == 100;
    assert sys.anuncios[aid].qtdDisponivelKg == 9;
    assert sys.negociacoes[nid].estado == Encomendada;

    // When (UC10): o Rui entrega a encomenda e a Teresa e o Antonio avaliam-se
    sys.AtribuirTransportador(eid, "rui");
    sys.MarcarEncomendaConfirmada(eid);
    sys.MarcarEncomendaEntregue(eid);
    var okAv1, erroAv1, _ := sys.RegistarAvaliacao("teresa", "antonio", eid, 5, "Bom preco e fruta fresca");
    var okAv2, erroAv2, _ := sys.RegistarAvaliacao("antonio", "teresa", eid, 4, "");

    // Then (UC10): as duas avaliacoes ficam registadas e as medias atualizadas,
    // sobre a encomenda feita ao preco negociado
    assert okAv1 && erroAv1 == AvOk && okAv2 && erroAv2 == AvOk;
    assert sys.utilizadores["antonio"].somaEstrelas == 5 && sys.utilizadores["antonio"].totalAvaliacoes == 1;
    assert sys.utilizadores["teresa"].somaEstrelas == 4 && sys.utilizadores["teresa"].totalAvaliacoes == 1;
    assert sys.encomendas[eid].estado == Entregue;
    assert sys.encomendas[eid].precoAcordadoCentimos == 100;
    assert sys.Valid();
  }

  // Contexto BDD de UC10: "Dado que a Teresa, o Antonio e o Rui tem sessao
  // iniciada E que a encomenda da Teresa ao Antonio, entregue pelo Rui, esta
  // 'Entregue'". Com entregue == false, a encomenda fica apenas 'Confirmada'.
  method {:timeLimit 120} PrepararUtilizadoresUC10() returns (sys: WasteMeNot)
    ensures fresh(sys) && sys.Valid()
    ensures sys.relogioAtual == 10
    ensures "joao" !in sys.utilizadores
    ensures "antonio" in sys.utilizadores && "teresa" in sys.utilizadores && "rui" in sys.utilizadores
    ensures sys.utilizadores["antonio"].papel == Produtor &&
      sys.utilizadores["teresa"].papel == Comprador &&
      sys.utilizadores["rui"].papel == Transporte
    ensures sys.utilizadores["antonio"].estadoConta == Ativa &&
      sys.utilizadores["antonio"].localQuinta == "Quinta do Vale"
    ensures sys.ProdutorAutenticado("antonio")
    ensures sys.utilizadores["antonio"].somaEstrelas == 0 &&
      sys.utilizadores["antonio"].totalAvaliacoes == 0
    ensures sys.utilizadores["teresa"].somaEstrelas == 0 &&
      sys.utilizadores["teresa"].totalAvaliacoes == 0
    ensures sys.utilizadores["rui"].somaEstrelas == 0 &&
      sys.utilizadores["rui"].totalAvaliacoes == 0
    ensures "antonio" in sys.sessoesAtivas &&
      "teresa" in sys.sessoesAtivas && "rui" in sys.sessoesAtivas
    ensures sys.avaliacoes == map[]
    ensures sys.anuncios == map[] && sys.encomendas == map[] && sys.negociacoes == map[]
    ensures sys.rascunhos == map[]
  {
    sys := new WasteMeNot(10);
    sys.RegistarUtilizador("antonio", "Antonio", Produtor, "Quinta do Vale");
    sys.RegistarUtilizador("teresa", "Teresa", Comprador, "");
    sys.RegistarUtilizador("rui", "Rui", Transporte, "");
    sys.IniciarSessao("antonio");
    sys.IniciarSessao("teresa");
    sys.IniciarSessao("rui");
  }

  method {:timeLimit 200} PrepararContextoUC10(entregue: bool) returns (sys: WasteMeNot, eid: EncomendaId)
    ensures fresh(sys) && sys.Valid()
    ensures "joao" !in sys.utilizadores
    ensures eid in sys.encomendas
    ensures sys.encomendas[eid].estado == (if entregue then Entregue else Confirmada)
    ensures sys.encomendas[eid].compradorId == "teresa"
    ensures sys.encomendas[eid].produtorId == "antonio"
    ensures sys.encomendas[eid].transportadorId == Some("rui")
    ensures "antonio" in sys.utilizadores && "teresa" in sys.utilizadores && "rui" in sys.utilizadores
    ensures sys.utilizadores["antonio"].papel == Produtor &&
      sys.utilizadores["teresa"].papel == Comprador &&
      sys.utilizadores["rui"].papel == Transporte
    ensures sys.utilizadores["antonio"].somaEstrelas == 0 && sys.utilizadores["antonio"].totalAvaliacoes == 0
    ensures sys.utilizadores["teresa"].totalAvaliacoes == 0 && sys.utilizadores["rui"].totalAvaliacoes == 0
    ensures sys.utilizadores["teresa"].somaEstrelas == 0 && sys.utilizadores["rui"].somaEstrelas == 0
    ensures "antonio" in sys.sessoesAtivas && "teresa" in sys.sessoesAtivas && "rui" in sys.sessoesAtivas
    ensures sys.avaliacoes == map[]
  {
    sys := PrepararUtilizadoresUC10();

    var okProduto, erroProduto := sys.ConfirmarOuCorrigirProdutoEQuantidade("antonio", "laranjas", 12);
    assert okProduto && erroProduto == SemErro;
    var okPreco, erroPreco := sys.DefinirPreco("antonio", 120);
    assert okPreco && erroPreco == SemErro;
    assert sys.ProdutorAutenticado("antonio");
    assert ModoRecolhaValido(NaQuinta, sys.utilizadores["antonio"].localQuinta);
    assert TaxaEntregaValida(false, 0);
    assert DataLimiteValida(34, sys.relogioAtual);
    var okRecolha, erroRecolha := sys.DefinirRecolhaEValidade("antonio", NaQuinta, false, 0, 34);
    assert okRecolha && erroRecolha == SemErro;
    var okP, _, idOpt := sys.PublicarAnuncio("antonio", true);
    assert okP && idOpt.Some?;
    var aid := idOpt.value;
    assert aid in sys.anuncios;
    assert AnuncioVisivelACompradores(sys.anuncios[aid], sys.relogioAtual);

    eid := sys.CriarEncomendaPendente("teresa", aid, 3, 120);
    sys.AtribuirTransportador(eid, "rui");
    sys.MarcarEncomendaConfirmada(eid);
    if entregue {
      sys.MarcarEncomendaEntregue(eid);
    }
  }

  // Cenario 1 (BDD — Fluxo principal): a Teresa avalia o produtor com 5 estrelas
  method Test_UC10_Cenario1_FluxoPrincipal_AvaliarProdutor()
  {
    var sys, eid := PrepararContextoUC10(true);

    // When: a Teresa da 5 estrelas ao Antonio e submete
    var ok, erro, avid := sys.RegistarAvaliacao("teresa", "antonio", eid, 5, "Fruta fresca e entrega pontual");

    // Then: avaliacao registada (Antonio, Teresa, encomenda) e media do Antonio atualizada
    assert ok && erro == AvOk && avid.Some?;
    var av := sys.avaliacoes[avid.value];
    assert av.avaliadoId == "antonio" && av.avaliadorId == "teresa" && av.encomendaId == eid;
    assert av.notaEstrelas == 5;
    assert sys.utilizadores["antonio"].somaEstrelas == 5;
    assert sys.utilizadores["antonio"].totalAvaliacoes == 1;
    // Os restantes utilizadores ficam inalterados.
    assert sys.utilizadores["teresa"].totalAvaliacoes == 0 && sys.utilizadores["rui"].totalAvaliacoes == 0;
  }

  // Cenario 2 (BDD — Extensao 1a): a Teresa avalia tambem o transportador na mesma encomenda
  method Test_UC10_Cenario2_Alternativa_AvaliarTransportador()
  {
    var sys, eid := PrepararContextoUC10(true);
    var ok1, _, avid1 := sys.RegistarAvaliacao("teresa", "antonio", eid, 5, "Fruta fresca");

    // When: a Teresa escolhe o Rui, da 4 estrelas e submete
    var ok2, erro2, avid2 := sys.RegistarAvaliacao("teresa", "rui", eid, 4, "");

    // Then: a avaliacao do Rui fica registada na mesma encomenda, sem afetar o Antonio
    assert ok1 && ok2 && erro2 == AvOk && avid1.Some? && avid2.Some?;
    assert avid1.value != avid2.value;
    assert sys.avaliacoes[avid2.value].avaliadoId == "rui";
    assert sys.avaliacoes[avid2.value].encomendaId == eid;
    assert sys.utilizadores["rui"].somaEstrelas == 4 && sys.utilizadores["rui"].totalAvaliacoes == 1;
    assert sys.utilizadores["antonio"].somaEstrelas == 5 && sys.utilizadores["antonio"].totalAvaliacoes == 1;
  }

  // Cenario 3 (BDD — Variante do ator): o produtor avalia o comprador
  method Test_UC10_Cenario3_Alternativa_ProdutorAvaliaComprador()
  {
    var sys, eid := PrepararContextoUC10(true);

    // When: o Antonio da 5 estrelas a Teresa e submete
    var ok, erro, avid := sys.RegistarAvaliacao("antonio", "teresa", eid, 5, "");

    // Then: avaliacao registada, associada a Teresa, ao Antonio e a encomenda
    assert ok && erro == AvOk && avid.Some?;
    assert sys.avaliacoes[avid.value].avaliadoId == "teresa";
    assert sys.avaliacoes[avid.value].avaliadorId == "antonio";
    assert sys.utilizadores["teresa"].somaEstrelas == 5 && sys.utilizadores["teresa"].totalAvaliacoes == 1;
  }

  // Cenario 5 (BDD — Extensao 2a): desistir antes de submeter nao regista nada
  method Test_UC10_Cenario5_Excecao_DesistirAntesDeSubmeter()
  {
    var sys, eid := PrepararContextoUC10(true);

    // Given/When: a Teresa comeca a avaliar o Antonio mas sai sem submeter
    // (nenhuma operacao de submissao e invocada)

    // Then: nenhuma avaliacao fica registada e nenhuma media muda
    assert sys.avaliacoes == map[];
    assert sys.utilizadores["antonio"].totalAvaliacoes == 0;
  }

  // Cenario 6 (BDD — Excecao): so se avalia depois da entrega
  method Test_UC10_Cenario6_Excecao_EncomendaNaoEntregue()
  {
    // Given: a encomenda esta apenas "Confirmada"
    var sys, eid := PrepararContextoUC10(false);
    assert sys.encomendas[eid].estado == Confirmada;

    // When: a Teresa tenta avaliar o Antonio
    var ok, erro, avid := sys.RegistarAvaliacao("teresa", "antonio", eid, 5, "");

    // Then: a aplicacao nao deixa e nada e registado
    assert !ok && erro == AvEncomendaNaoEntregue && avid == None;
    assert sys.avaliacoes == map[];
    assert sys.utilizadores["antonio"].totalAvaliacoes == 0;

    // E depois da entrega ja e possivel avaliar (contraparte positiva)
    sys.MarcarEncomendaEntregue(eid);
    var ok2, erro2, _ := sys.RegistarAvaliacao("teresa", "antonio", eid, 5, "");
    assert ok2 && erro2 == AvOk;
  }

  // Cenario 7 (BDD — Excecao): nota obrigatoria entre 1 e 5 estrelas
  method Test_UC10_Cenario7_Excecao_AvaliacaoSemNotaValida()
  {
    var sys, eid := PrepararContextoUC10(true);

    // When: a Teresa tenta submeter sem nota (0) ou com nota fora da escala (6)
    var ok0, erro0, _ := sys.RegistarAvaliacao("teresa", "antonio", eid, 0, "");
    var ok6, erro6, _ := sys.RegistarAvaliacao("teresa", "antonio", eid, 6, "");

    // Then: a aplicacao pede uma nota de 1 a 5 e nada e registado
    assert !ok0 && erro0 == AvNotaInvalida;
    assert !ok6 && erro6 == AvNotaInvalida;
    assert sys.avaliacoes == map[];
    assert sys.utilizadores["antonio"].somaEstrelas == 0 && sys.utilizadores["antonio"].totalAvaliacoes == 0;

    // Os limites 1 e 5 sao aceites (fronteira da escala)
    var ok1, erro1, _ := sys.RegistarAvaliacao("teresa", "antonio", eid, 1, "");
    assert ok1 && erro1 == AvOk;
  }

  // Cenario 8 (regras do invariante [I8]): auto-avaliacao, duplicado, nao
  // participante e falta de sessao sao recusados sem alterar o estado
  method {:timeLimit 120} Test_UC10_Cenario8_Negativos_AutoDuplicadoNaoParticipanteSemSessao()
  {
    var sys, eid := PrepararContextoUC10(true);

    // Auto-avaliacao
    var okA, erroA, _ := sys.RegistarAvaliacao("teresa", "teresa", eid, 5, "");
    assert !okA && erroA == AvAutoAvaliacao;

    // Avaliado que nao participou na encomenda
    sys.RegistarUtilizador("joao", "Joao", Comprador, "");
    sys.IniciarSessao("joao");
    var okN, erroN, _ := sys.RegistarAvaliacao("teresa", "joao", eid, 5, "");
    assert !okN && erroN == AvNaoParticipante;
    // Avaliador que nao participou na encomenda
    var okN2, erroN2, _ := sys.RegistarAvaliacao("joao", "antonio", eid, 5, "");
    assert !okN2 && erroN2 == AvNaoParticipante;

    // Duplicado: a Teresa so pode avaliar o Antonio uma vez por encomenda
    var okD1, _, avD1 := sys.RegistarAvaliacao("teresa", "antonio", eid, 5, "");
    assert okD1 && avD1.Some?;
    // Testemunha do existencial de JaAvaliou: a avaliacao acabada de registar.
    assert avD1.value in sys.avaliacoes &&
           sys.avaliacoes[avD1.value].encomendaId == eid &&
           sys.avaliacoes[avD1.value].avaliadorId == "teresa" &&
           sys.avaliacoes[avD1.value].avaliadoId == "antonio";
    assert sys.JaAvaliou(eid, "teresa", "antonio");
    var okD2, erroD2, _ := sys.RegistarAvaliacao("teresa", "antonio", eid, 1, "");
    assert okD1 && !okD2 && erroD2 == AvDuplicada;
    assert sys.utilizadores["antonio"].somaEstrelas == 5 && sys.utilizadores["antonio"].totalAvaliacoes == 1;

    // Sem sessao iniciada (UC14)
    sys.TerminarSessao("rui");
    var okS, erroS, _ := sys.RegistarAvaliacao("rui", "antonio", eid, 4, "");
    assert !okS && erroS == AvSessaoNaoIniciada;
  }

  // Cenario 9 (BDD — media publica): varias avaliacoes ao mesmo utilizador
  // mantem a media coerente em [1, 5] (aritmetica inteira exata)
  method Test_UC10_Cenario9_MediaCoerenteComVariasAvaliacoes()
  {
    var sys, eid := PrepararContextoUC10(true);

    // When: a Teresa (5 estrelas) e o Rui (3 estrelas) avaliam o Antonio
    var ok1, _, _ := sys.RegistarAvaliacao("teresa", "antonio", eid, 5, "");
    var ok2, _, _ := sys.RegistarAvaliacao("rui", "antonio", eid, 3, "");

    // Then: soma 8, total 2 (media 4) e o invariante [I2] 1 <= media <= 5 mantem-se
    assert ok1 && ok2;
    var u := sys.utilizadores["antonio"];
    assert u.somaEstrelas == 8 && u.totalAvaliacoes == 2;
    assert u.totalAvaliacoes <= u.somaEstrelas <= 5 * u.totalAvaliacoes;
  }

  // ==========================================================================
  // 7. PONTO DE ENTRADA EXECUTAVEL: Main()
  // ==========================================================================
  method Main()
  {
    Test_Cenario1_FluxoPrincipal_PublicarComFotografia();
    Test_Cenario2_Alternativo_CorrigirProdutoSugerido();
    Test_Cenario3_Excecao_FotografiaSemUtilidade();
    Test_Cenario4_Excecao_QuantidadeInvalida();
    Test_Cenario5_Excecao_PrecoInvalido();
    Test_Cenario6_Alternativo_OferecerProdutoGratuito();
    Test_Cenario7_Excecao_PublicarSemRedeESincronizar();
    Test_Cenario8_Conflito_OfflineExpiradoDescartado();
    Test_Cenario9_PontoDeEncontroEEntregaComTaxa();
    Test_Cenario10_OrdemAlternativaPassosWhen();
    Test_Cenario11a_Conflito_RetirarAnuncioComEncomendaAtiva();
    Test_Cenario11b_RetirarAnuncioSemEncomendas_E_GarantiaMinima();
    Test_Cenario12_Negativos_SessaoPapelEExpiracao();
    Test_Cenario13_Seguranca_AutorizacaoProdutoVazioESessao();
    Test_UC10_Cenario1_FluxoPrincipal_AvaliarProdutor();
    Test_UC10_Cenario2_Alternativa_AvaliarTransportador();
    Test_UC10_Cenario3_Alternativa_ProdutorAvaliaComprador();
    Test_UC10_Cenario5_Excecao_DesistirAntesDeSubmeter();
    Test_UC10_Cenario6_Excecao_EncomendaNaoEntregue();
    Test_UC10_Cenario7_Excecao_AvaliacaoSemNotaValida();
    Test_UC10_Cenario8_Negativos_AutoDuplicadoNaoParticipanteSemSessao();
    Test_UC10_Cenario9_MediaCoerenteComVariasAvaliacoes();
    Test_UC15_FluxoPrincipal_AceitarContrapropostaEEncomendar();
    Test_UC15_EncomendaNegociadaDuplicadaNaoAlteraEstado();
    Test_UC15_ContrapropostaDoComprador();
    Test_UC15_RejeitarMantemEncomendaAoPrecoListado();
    Test_UC15_DesistenciaDoComprador();
    Test_UC15_ValidacaoDePrecoTurnoESessao();
    Test_UC15_Negativos_PapelEParticipante();
    Test_UC15_Negativos_QuantidadeStockEParticipante();
    Test_UC15_Conflito_AnuncioExpiraAposAceite();
    Test_UC15_Conflito_AnuncioRetiradoAposAceite();
    Test_Integracao_PublicarNegociarEncomendarEAvaliar();
    print "Waste me Not (UC01 -> UC15 -> UC10): cenario integrado executado e verificado!\n";
    print "Waste me Not (UC15 Negociar preco): todos os cenarios BDD executados e verificados!\n";
    print "Waste me Not (UC10 Avaliar): todos os cenarios BDD de UC10 executados e verificados!\n";
    print "Waste me Not (UC01 Criar Anuncio): todos os 14 cenarios BDD executados e verificados com sucesso!\n";
  }
}

// ============================================================================
// NOTAS DO TUTORIAL 3 (REQUISITO 7): PRESSUPOSTOS, AMBIGUIDADES E OMISSOES
// ============================================================================
// (a) Pressupostos assumidos:
//   1. Precos e taxas modelados em centimos inteiros (type Centimos = int, ex.:
//      120 == 1,20 EUR) para evitar imprecisoes de virgula flutuante e manter a
//      verificacao SMT decidivel.
//   2. Tempo modelado como relogio logico inteiro em horas (type Timestamp = int);
//      "Disponivel ate amanha" corresponde a relogioAtual + 24.
//   3. Quantidades modeladas como inteiros positivos (kg ou unidades discretas,
//      > 0) coerentes com os exemplos do D2 ("12 kg", "3 kg").
//   4. Cada produtor tem no maximo um rascunho de criacao em curso de cada vez
//      (rascunhos[produtorId]).
//
// (b) Aspetos deixados ambiguos nos cenarios BDD do D2:
//   1. "Fotografia obrigatoria vs opcional": US-01 inicia com foto e UC01
//      extensao 1a permite indicar produto/quantidade a mao quando UC02 falha.
//      O modelo regista `temFoto: bool` e permite publicar manualmente apos
//      falha do reconhecimento, preservando todos os campos obrigatorios.
//   2. "Data limite expirada num anuncio offline (US-06.3)": o D2 diz que a app
//      pergunta se quer publicar na mesma ou descartar. Por seguranca de
//      frescura, SincronizarAnuncioOffline bloqueia publicacao automatica de
//      anuncios expirados (RascunhoExpirado) e oferece descarte explicito.
//   3. "Unidade de quantidade (kg vs unidades)" e "categoria estetica": os
//      cenarios BDD de UC01 usam apenas kg e nao diferenciam categoria estetica.
//
// (c) O que o modelo omite deliberadamente:
//   1. Requisitos nao-funcionais de tempo real ("publicar em menos de 1 minuto",
//      US-01.3) e processamento real de imagem/visao por computador (isolado via
//      datatype SugestaoFoto, equivalente a ACL do DDD).
//   2. Filtragem geografica/calculo de distancias GPS ("a 2 km") e notificacoes
//      push/UI ("Anuncio publicado"), abstraidos para o predicado observavel
//      AnuncioVisivelACompradores.
//   3. UC10 limita-se a avaliacoes entre participantes; UC15 modela negociacao
//      de preco por turnos e encomenda com o preco aceite. Ambas reutilizam os
//      tipos, estruturas e invariantes ([I2], [I7], [I8], [I9]) partilhados.
//
// ----------------------------------------------------------------------------
// UC10 Avaliar
// ----------------------------------------------------------------------------
// (a) Pressupostos assumidos:
//   1. A nota e um inteiro de 1 a 5; a media e guardada como par (somaEstrelas,
//      totalAvaliacoes) em aritmetica inteira exata, sem divisao.
//   2. A mudanca de estado da encomenda (Pendente -> Confirmada -> Entregue) e
//      modelada sem ator (AtribuirTransportador, MarcarEncomenda*); o foco e a
//      avaliacao.
//   3. O comentario e uma string livre, sem restricoes.
//
// (b) Aspetos deixados ambiguos nos cenarios BDD do D2:
//   1. US-19.3 e US-30.3 dizem que "a aplicacao nao deixa" avaliar antes da
//      entrega; o BDD nao distingue encomenda inexistente de nao entregue.
//      Modelamos erros separados (AvEncomendaInexistente, AvEncomendaNaoEntregue).
//   2. O D2 nao diz se um participante pode corrigir ou apagar uma avaliacao.
//      Assumimos que nao (AvDuplicada).
//
// (c) O que o modelo omite deliberadamente:
//   1. Cenario 4 do BDD (avaliar a frescura do produto, Extensao 2b, US-29):
//      exige um tipo novo (frescura, estado, pesticidas) e mexer no modelo
//      partilhado, o que afeta UC01 e UC15. Fica fora; os outros 6 cenarios
//      estao cobertos.
//   2. Apresentacao do comentario no perfil, ordenacao das avaliacoes e media
//      arredondada para exibicao.
//
// ----------------------------------------------------------------------------
// UC15 Negociar preco
// ----------------------------------------------------------------------------
// (a) Pressupostos assumidos:
//   1. Valores monetarios sao inteiros em centimos; nao ha arredondamento.
//   2. PrecoValido permite zero (oferta), como nos anuncios.
//   3. Uma proposta inicial tem de ser diferente do preco anunciado; uma
//      contraproposta tem de ser diferente do valor atualmente proposto.
//   4. Aceitar e um estado da negociacao; a encomenda so e criada numa
//      operacao posterior (CriarEncomendaNegociada), que reserva o stock.
//   5. O D2 define quatro estados (Aberta, Contraproposta, Aceite, Rejeitada).
//      O modelo acrescenta Retirada (desistencia do comprador, distinta da
//      rejeicao do produtor) e Encomendada (impede duas encomendas do mesmo
//      acordo).
//
// (b) Aspetos deixados ambiguos nos cenarios BDD do D2:
//   1. Propor o preco anunciado e recusado (NgPrecoIgualAoAnuncio); a
//      interface poderia, em alternativa, trata-lo como encomenda normal.
//   2. Rejeitar e so do produtor e desistir so do comprador.
//   3. Nao ha prazo de expiracao da negociacao nem limite de contrapropostas.
//   4. A visibilidade do anuncio e revalidada ao criar a encomenda: um acordo
//      aceite nao permite encomendar se o anuncio expirou ou foi retirado
//      (conflito UC01 <-> UC15, NgAnuncioIndisponivel).
//
// (c) O que o modelo omite deliberadamente:
//   1. Pagamento, retencao, reembolso e taxas de entrega.
//   2. Persistencia, notificacoes, interface e concorrencia entre dispositivos.
//   3. Historico completo das propostas; guarda-se so o preco atual e o
//      ultimo proponente.
// ============================================================================
