// Dafny program WasteMeNot.dfy compiled into C#
// To recompile, you will need the libraries
//     System.Runtime.Numerics.dll System.Collections.Immutable.dll
// but the 'dotnet' tool in .NET should pick those up automatically.
// Optionally, you may want to include compiler switches like
//     /debug /nowarn:162,164,168,183,219,436,1717,1718

using System;
using System.Numerics;
using System.Collections;
[assembly: DafnyAssembly.DafnySourceAttribute(@"// dafny 4.11.0.0
// Command-line arguments: run --no-verify c:\Users\Mariana\OneDrive\Ambiente de Trabalho\Apagar esta pasta depois\Wastenot\Waste-me-Not-res\src\WasteMeNot.dfy
// WasteMeNot.dfy


module WasteMeNotSpec {
  predicate ProdutoValido(produto: string)
    decreases produto
  {
    |produto| > 0
  }

  predicate QuantidadeValida(qtdKg: int)
    decreases qtdKg
  {
    qtdKg > 0
  }

  predicate PrecoValido(precoCentimos: Centimos)
    decreases precoCentimos
  {
    precoCentimos >= 0
  }

  predicate EOfertaGratuita(precoCentimos: Centimos)
    decreases precoCentimos
  {
    precoCentimos == 0
  }

  predicate DataLimiteValida(disponivelAte: Timestamp, agora: Timestamp)
    decreases disponivelAte, agora
  {
    disponivelAte > agora
  }

  function ResolverLocalRecolha(modo: ModoRecolha, localQuinta: string): string
    decreases modo, localQuinta
  {
    match modo
    case NaQuinta() =>
      localQuinta
    case PontoEncontro(local) =>
      local
  }

  predicate ModoRecolhaValido(modo: ModoRecolha, localQuinta: string)
    decreases modo, localQuinta
  {
    |ResolverLocalRecolha(modo, localQuinta)| > 0
  }

  predicate TaxaEntregaValida(permiteEntrega: bool, taxaCentimos: Centimos)
    decreases permiteEntrega, taxaCentimos
  {
    if permiteEntrega then
      taxaCentimos >= 0
    else
      taxaCentimos == 0
  }

  predicate CamposRascunhoPreenchidos(r: RascunhoAnuncio)
    decreases r
  {
    r.produto.Some? &&
    r.quantidadeKg.Some? &&
    r.precoCentimos.Some? &&
    r.modoRecolha.Some? &&
    r.disponivelAte.Some?
  }

  predicate RascunhoCompletoEValido(r: RascunhoAnuncio, u: Utilizador, agora: Timestamp)
    decreases r, u, agora
  {
    CamposRascunhoPreenchidos(r) &&
    ProdutoValido(r.produto.value) &&
    QuantidadeValida(r.quantidadeKg.value) &&
    PrecoValido(r.precoCentimos.value) &&
    ModoRecolhaValido(r.modoRecolha.value, u.localQuinta) &&
    TaxaEntregaValida(r.permiteEntrega, r.taxaEntregaCentimos) &&
    DataLimiteValida(r.disponivelAte.value, agora)
  }

  predicate AnuncioVisivelACompradores(a: Anuncio, agora: Timestamp)
    decreases a, agora
  {
    a.estado == Ativo &&
    a.qtdDisponivelKg > 0 &&
    a.disponivelAte > agora
  }

  predicate EncomendaAtiva(e: Encomenda)
    decreases e
  {
    e.estado == Pendente || e.estado == Confirmada
  }

  predicate NotaEstrelasValida(nota: int)
    decreases nota
  {
    1 <= nota <= 5
  }

  predicate ParticipouNaEncomenda(uid: UtilizadorId, e: Encomenda)
    decreases uid, e
  {
    uid == e.compradorId || uid == e.produtorId || (e.transportadorId.Some? && uid == e.transportadorId.value)
  }

  predicate NegociacaoAberta(n: Negociacao)
    decreases n
  {
    n.estado == Aberta || n.estado == Contraproposta
  }

  function RascunhoVazio(produtorId: UtilizadorId): RascunhoAnuncio
    decreases produtorId
  {
    RascunhoAnuncio(produtorId, false, None, None, None, None, false, 0, None)
  }

  method {:timeLimit 120} Test_Cenario1_FluxoPrincipal_PublicarComFotografia()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale, Coimbra"");
    sys.IniciarSessao(""antonio"");
    var okFoto, errFoto := sys.AplicarSugestaoFoto(""antonio"", Sugestao(""laranjas"", 12));
    assert okFoto && errFoto == SemErro;
    var okConf, errConf := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 12);
    var okPreco, errPreco := sys.DefinirPreco(""antonio"", 120);
    var okRec, errRec := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    var okPub, errPub, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert okConf && errConf == SemErro;
    assert okPreco && errPreco == SemErro;
    assert okRec && errRec == SemErro;
    assert okPub && errPub == SemErro && idOpt.Some?;
    var id := idOpt.value;
    assert id in sys.anuncios;
    assert sys.anuncios[id].estado == Ativo;
    assert sys.anuncios[id].produto == ""laranjas"";
    assert sys.anuncios[id].qtdDisponivelKg == 12;
    assert sys.anuncios[id].precoCentimos == 120;
    assert sys.anuncios[id].localRecolhaPublico == ""Quinta do Vale, Coimbra"";
    assert sys.anuncios[id].disponivelAte == 34;
    assert AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);
    var visiveis := sys.ListarAnunciosVisiveis();
    assert id in visiveis;
  }

  method Test_Cenario2_Alternativo_CorrigirProdutoSugerido()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.IniciarSessao(""antonio"");
    var okFoto, _ /* _v0 */ := sys.AplicarSugestaoFoto(""antonio"", Sugestao(""limoes"", 5));
    assert okFoto;
    var okCorr, errCorr := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 12);
    var okPreco, _ /* _v1 */ := sys.DefinirPreco(""antonio"", 120);
    var okRec, _ /* _v2 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    var okPub, _ /* _v3 */, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert okCorr && errCorr == SemErro;
    assert okPreco && okRec && okPub && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert a.temFoto == true;
    assert a.produto == ""laranjas"";
    assert a.qtdDisponivelKg == 12;
  }

  method {:timeLimit 120} Test_Cenario3_Excecao_FotografiaSemUtilidade()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.IniciarSessao(""antonio"");
    var okPreco, _ /* _v4 */ := sys.DefinirPreco(""antonio"", 150);
    var okRec, _ /* _v5 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    assert okPreco && okRec;
    var okFoto, errFoto := sys.AplicarSugestaoFoto(""antonio"", SemSugestao);
    assert !okFoto && errFoto == FotografiaSemUtilidade;
    assert |sys.anuncios| == 0;
    assert ""antonio"" in sys.rascunhos;
    assert sys.rascunhos[""antonio""].precoCentimos == Some(150);
    assert sys.rascunhos[""antonio""].disponivelAte == Some(34);
    var okManual, errManual := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""macas"", 8);
    var okPub, errPub, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert okManual && errManual == SemErro;
    assert okPub && errPub == SemErro && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert a.produto == ""macas"" && a.qtdDisponivelKg == 8 && a.precoCentimos == 150;
  }

  method Test_Cenario4_Excecao_QuantidadeInvalida()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.IniciarSessao(""antonio"");
    var okPreco, _ /* _v6 */ := sys.DefinirPreco(""antonio"", 120);
    var okRec, _ /* _v7 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    assert okPreco && okRec;
    var okZero, errZero := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 0);
    var okNeg, errNeg := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", -3);
    var okPub, errPub, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert !okZero && errZero == QuantidadeInvalida;
    assert !okNeg && errNeg == QuantidadeInvalida;
    assert !okPub && errPub == RascunhoIncompleto && idOpt == None;
    assert |sys.anuncios| == 0;
  }

  method Test_Cenario5_Excecao_PrecoInvalido()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.IniciarSessao(""antonio"");
    var okProd, _ /* _v8 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 10);
    var okRec, _ /* _v9 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    assert okProd && okRec;
    var okPreco, errPreco := sys.DefinirPreco(""antonio"", -50);
    var okPub, errPub, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert !okPreco && errPreco == PrecoInvalido;
    assert !okPub && errPub == RascunhoIncompleto && idOpt == None;
    assert |sys.anuncios| == 0;
  }

  method Test_Cenario6_Alternativo_OferecerProdutoGratuito()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.IniciarSessao(""antonio"");
    var okProd, _ /* _v10 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""figos"", 4);
    var okPreco, errPreco := sys.DefinirPreco(""antonio"", 0);
    var okRec, _ /* _v11 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 20);
    var okPub, errPub, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert okProd && okPreco && errPreco == SemErro;
    assert okRec && okPub && errPub == SemErro && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert EOfertaGratuita(a.precoCentimos);
    assert AnuncioVisivelACompradores(a, sys.relogioAtual);
  }

  method {:timeLimit 120} Test_Cenario7_Excecao_PublicarSemRedeESincronizar()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.IniciarSessao(""antonio"");
    var ok1, _ /* _v12 */ := sys.AplicarSugestaoFoto(""antonio"", Sugestao(""laranjas"", 12));
    var ok2, _ /* _v13 */ := sys.DefinirPreco(""antonio"", 120);
    var ok3, _ /* _v14 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    assert ok1 && ok2 && ok3;
    var okPub, errPub, idOpt := sys.PublicarAnuncio(""antonio"", false);
    assert okPub && errPub == SemErro && idOpt.Some?;
    var id := idOpt.value;
    assert sys.anuncios[id].estado == PorEnviar;
    assert !AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);
    sys.AvancarRelogioEExpirar(2);
    var okSync, errSync := sys.SincronizarAnuncioOffline(""antonio"", id);
    assert okSync && errSync == SemErro;
    assert sys.anuncios[id].estado == Ativo;
    assert AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);
  }

  method Test_Cenario8_Conflito_OfflineExpiradoDescartado()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.IniciarSessao(""antonio"");
    var ok1, _ /* _v15 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""morangos"", 3);
    var ok2, _ /* _v16 */ := sys.DefinirPreco(""antonio"", 250);
    var ok3, _ /* _v17 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 20);
    var okPub, _ /* _v18 */, idOpt := sys.PublicarAnuncio(""antonio"", false);
    assert ok1 && ok2 && ok3 && okPub && idOpt.Some?;
    var id := idOpt.value;
    sys.AvancarRelogioEExpirar(15);
    var okSync, errSync := sys.SincronizarAnuncioOffline(""antonio"", id);
    assert !okSync && errSync == RascunhoExpirado;
    assert sys.anuncios[id].estado == PorEnviar;
    assert !AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);
    var okDesc, errDesc := sys.DescartarAnuncioOffline(""antonio"", id);
    assert okDesc && errDesc == SemErro;
    assert sys.anuncios[id].estado == Retirado;
  }

  method {:timeLimit 120} Test_Cenario9_PontoDeEncontroEEntregaComTaxa()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Rua Secreta da Quinta, 42"");
    sys.IniciarSessao(""antonio"");
    var ok1, _ /* _v19 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""tomates"", 6);
    var ok2, _ /* _v20 */ := sys.DefinirPreco(""antonio"", 180);
    var okBadLoc, errBadLoc := sys.DefinirRecolhaEValidade(""antonio"", PontoEncontro(""""), true, 300, 34);
    var okBadTax, errBadTax := sys.DefinirRecolhaEValidade(""antonio"", PontoEncontro(""Largo da Igreja""), true, -100, 34);
    assert !okBadLoc && errBadLoc == LocalRecolhaInvalido;
    assert !okBadTax && errBadTax == TaxaEntregaInvalida;
    var okRec, errRec := sys.DefinirRecolhaEValidade(""antonio"", PontoEncontro(""Largo da Igreja""), true, 300, 34);
    var okPub, errPub, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert ok1 && ok2 && okRec && errRec == SemErro;
    assert okPub && errPub == SemErro && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert a.localRecolhaPublico == ""Largo da Igreja"";
    assert a.localRecolhaPublico != ""Rua Secreta da Quinta, 42"";
    assert a.permiteEntrega && a.taxaEntregaCentimos == 300;
  }

  method Test_Cenario10_OrdemAlternativaPassosWhen()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.IniciarSessao(""antonio"");
    var okRec, _ /* _v21 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    var okPreco, _ /* _v22 */ := sys.DefinirPreco(""antonio"", 120);
    var okProd, _ /* _v23 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 12);
    var okPub, errPub, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert okRec && okPreco && okProd && okPub && errPub == SemErro && idOpt.Some?;
    var a := sys.anuncios[idOpt.value];
    assert a.estado == Ativo && a.produto == ""laranjas"" && a.qtdDisponivelKg == 12 && a.precoCentimos == 120 && a.disponivelAte == 34;
    assert AnuncioVisivelACompradores(a, sys.relogioAtual);
  }

  method {:timeLimit 120} Test_Cenario11a_Conflito_RetirarAnuncioComEncomendaAtiva()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.RegistarUtilizador(""teresa"", ""Teresa"", Comprador, """");
    sys.IniciarSessao(""antonio"");
    sys.IniciarSessao(""teresa"");
    var _ /* _v24 */, _ /* _v25 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 12);
    var _ /* _v26 */, _ /* _v27 */ := sys.DefinirPreco(""antonio"", 120);
    var _ /* _v28 */, _ /* _v29 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    var okP1, _ /* _v30 */, id1Opt := sys.PublicarAnuncio(""antonio"", true);
    assert okP1 && id1Opt.Some?;
    var id1 := id1Opt.value;
    var eid := sys.CriarEncomendaPendente(""teresa"", id1, 3, 120);
    assert eid in sys.encomendas && sys.anuncios[id1].qtdDisponivelKg == 9;
    var okRet1, errRet1 := sys.RetirarAnuncio(""antonio"", id1);
    assert !okRet1 && errRet1 == EncomendasAtivasExistentes;
    assert sys.anuncios[id1].estado == Ativo;
  }

  method {:timeLimit 120} Test_Cenario11b_RetirarAnuncioSemEncomendas_E_GarantiaMinima()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.IniciarSessao(""antonio"");
    var _ /* _v31 */, _ /* _v32 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 12);
    var _ /* _v33 */, _ /* _v34 */ := sys.DefinirPreco(""antonio"", 120);
    var _ /* _v35 */, _ /* _v36 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    var okP1, _ /* _v37 */, id1Opt := sys.PublicarAnuncio(""antonio"", true);
    assert okP1 && id1Opt.Some?;
    var id1 := id1Opt.value;
    var _ /* _v38 */, _ /* _v39 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""limoes"", 5);
    var _ /* _v40 */, _ /* _v41 */ := sys.DefinirPreco(""antonio"", 100);
    var _ /* _v42 */, _ /* _v43 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    var okP2, _ /* _v44 */, id2Opt := sys.PublicarAnuncio(""antonio"", true);
    assert okP2 && id2Opt.Some?;
    var id2 := id2Opt.value;
    assert id1 != id2;
    assert sys.anuncios[id1].produto == ""laranjas"" && sys.anuncios[id1].qtdDisponivelKg == 12;
    var okRet2, errRet2 := sys.RetirarAnuncio(""antonio"", id2);
    assert okRet2 && errRet2 == SemErro;
    assert sys.anuncios[id2].estado == Retirado;
    assert !AnuncioVisivelACompradores(sys.anuncios[id2], sys.relogioAtual);
    assert sys.anuncios[id1].estado == Ativo;
  }

  method {:timeLimit 120} Test_Cenario12_Negativos_SessaoPapelEExpiracao()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.RegistarUtilizador(""teresa"", ""Teresa"", Comprador, """");
    sys.IniciarSessao(""teresa"");
    var okSemSessao, errSemSessao := sys.DefinirPreco(""antonio"", 100);
    var okPapel, errPapel := sys.DefinirPreco(""teresa"", 100);
    assert !okSemSessao && errSemSessao == SessaoNaoIniciada;
    assert !okPapel && errPapel == UtilizadorNaoProdutor;
    sys.IniciarSessao(""antonio"");
    var okDataBad, errDataBad := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 10);
    assert !okDataBad && errDataBad == DataLimiteInvalida;
    var _ /* _v45 */, _ /* _v46 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""peras"", 7);
    var _ /* _v47 */, _ /* _v48 */ := sys.DefinirPreco(""antonio"", 130);
    var _ /* _v49 */, _ /* _v50 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 20);
    var okPub, _ /* _v51 */, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert okPub && idOpt.Some?;
    var id := idOpt.value;
    sys.AvancarRelogioEExpirar(10);
    assert sys.anuncios[id].estado == Expirado;
    assert !AnuncioVisivelACompradores(sys.anuncios[id], sys.relogioAtual);
    var visiveis := sys.ListarAnunciosVisiveis();
    assert id !in visiveis;
  }

  method {:timeLimit 120} Test_Cenario13_Seguranca_AutorizacaoProdutoVazioESessao()
  {
    var sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.RegistarUtilizador(""manuel"", ""Manuel"", Produtor, ""Quinta da Serra"");
    sys.IniciarSessao(""antonio"");
    sys.IniciarSessao(""manuel"");
    var okVazio, errVazio := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", """", 5);
    assert !okVazio && errVazio == ProdutoInvalido;
    var _ /* _v52 */, _ /* _v53 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 8);
    var _ /* _v54 */, _ /* _v55 */ := sys.DefinirPreco(""antonio"", 100);
    var _ /* _v56 */, _ /* _v57 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    var okPub, _ /* _v58 */, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert okPub && idOpt.Some?;
    var id := idOpt.value;
    var okAlheio, errAlheio := sys.RetirarAnuncio(""manuel"", id);
    assert !okAlheio && errAlheio == NaoEProprietario;
    assert sys.anuncios[id].estado == Ativo;
    sys.TerminarSessao(""antonio"");
    var okPosLogout, errPosLogout := sys.DefinirPreco(""antonio"", 90);
    assert !okPosLogout && errPosLogout == SessaoNaoIniciada;
  }

  method {:timeLimit 120} PrepararContextoUC15() returns (sys: WasteMeNot, aid: AnuncioId)
    ensures fresh(sys) && sys.Valid()
    ensures aid in sys.anuncios && sys.anuncios[aid].estado == Ativo
    ensures sys.anuncios[aid].precoCentimos == 120
    ensures sys.anuncios[aid].produtorId == ""antonio""
    ensures sys.anuncios[aid].qtdDisponivelKg == 12
    ensures aid in sys.anuncios && AnuncioVisivelACompradores(sys.anuncios[aid], sys.relogioAtual)
    ensures ""antonio"" in sys.utilizadores && ""teresa"" in sys.utilizadores && sys.utilizadores[""antonio""].papel == Produtor && sys.utilizadores[""teresa""].papel == Comprador
    ensures ""antonio"" in sys.sessoesAtivas && ""teresa"" in sys.sessoesAtivas
    ensures sys.negociacoes == map[]
  {
    sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.RegistarUtilizador(""teresa"", ""Teresa"", Comprador, """");
    sys.IniciarSessao(""antonio"");
    sys.IniciarSessao(""teresa"");
    var _ /* _v59 */, _ /* _v60 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 12);
    var _ /* _v61 */, _ /* _v62 */ := sys.DefinirPreco(""antonio"", 120);
    var _ /* _v63 */, _ /* _v64 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    var ok, _ /* _v65 */, aidOpt := sys.PublicarAnuncio(""antonio"", true);
    assert ok && aidOpt.Some?;
    aid := aidOpt.value;
  }

  method {:timeLimit 120} PrepararNegociacaoAceiteUC15() returns (sys: WasteMeNot, nid: NegociacaoId)
    ensures fresh(sys) && sys.Valid()
    ensures nid in sys.negociacoes && sys.negociacoes[nid].estado == Aceite && sys.negociacoes[nid].precoPropostoCentimos == 110 && sys.negociacoes[nid].compradorId == ""teresa"" && sys.negociacoes[nid].anuncioId in sys.anuncios && sys.anuncios[sys.negociacoes[nid].anuncioId].qtdDisponivelKg == 12 && AnuncioVisivelACompradores(sys.anuncios[sys.negociacoes[nid].anuncioId], sys.relogioAtual)
    ensures ""teresa"" in sys.utilizadores && sys.utilizadores[""teresa""].papel == Comprador && ""teresa"" in sys.sessoesAtivas
  {
    var aid: AnuncioId;
    sys, aid := PrepararContextoUC15();
    var okP, errP, nidOpt := sys.ProporPreco(""teresa"", aid, 100);
    assert okP && errP == NgOk && nidOpt.Some?;
    nid := nidOpt.value;
    var okC, errC := sys.EnviarContraproposta(""antonio"", nid, 110);
    assert okC && errC == NgOk;
    var okA, errA := sys.AceitarProposta(""teresa"", nid);
    assert okA && errA == NgOk;
  }

  method {:timeLimit 120} Test_UC15_FluxoPrincipal_AceitarContrapropostaEEncomendar()
  {
    var sys, nid := PrepararNegociacaoAceiteUC15();
    var okE, errE, eidOpt, agreedPriceOpt := sys.CriarEncomendaNegociada(""teresa"", nid, 2);
    assert okE;
    assert errE == NgOk;
    assert eidOpt.Some?;
    assert agreedPriceOpt == Some(110);
    var eid := eidOpt.value;
    assert eid in sys.encomendas;
    assert sys.encomendas[eid].precoAcordadoCentimos == 110;
    assert sys.encomendas[eid].qtdReservadaKg == 2;
    assert sys.anuncios[sys.negociacoes[nid].anuncioId].qtdDisponivelKg == 10;
    assert sys.negociacoes[nid].estado == Encomendada;
    assert sys.Valid();
  }

  method {:timeLimit 120} Test_UC15_EncomendaNegociadaDuplicadaNaoAlteraEstado()
  {
    var sys, nid := PrepararNegociacaoAceiteUC15();
    var okE, _ /* _v66 */, eidOpt, _ /* _v67 */ := sys.CriarEncomendaNegociada(""teresa"", nid, 2);
    assert okE && eidOpt.Some?;
    var oldEncomendas := sys.encomendas;
    var aid := sys.negociacoes[nid].anuncioId;
    var oldStock := sys.anuncios[aid].qtdDisponivelKg;
    var okDup, errDup, dupEid, dupPrice := sys.CriarEncomendaNegociada(""teresa"", nid, 1);
    assert !okDup;
    assert errDup == NgNegociacaoNaoAceite;
    assert dupEid == None && dupPrice == None;
    assert sys.encomendas == oldEncomendas;
    assert sys.anuncios[aid].qtdDisponivelKg == oldStock;
    assert sys.Valid();
  }

  method Test_UC15_ContrapropostaDoComprador()
  {
    var sys, aid := PrepararContextoUC15();
    var _ /* _v68 */, _ /* _v69 */, nidOpt := sys.ProporPreco(""teresa"", aid, 100);
    assert nidOpt.Some?;
    var nid := nidOpt.value;
    var okP, errP := sys.EnviarContraproposta(""antonio"", nid, 110);
    var okC, errC := sys.EnviarContraproposta(""teresa"", nid, 105);
    assert okP && errP == NgOk && okC && errC == NgOk;
    assert sys.negociacoes[nid].ultimoProponenteId == ""teresa"";
    assert sys.negociacoes[nid].precoPropostoCentimos == 105;
    var okA, errA := sys.AceitarProposta(""antonio"", nid);
    assert okA && errA == NgOk && sys.negociacoes[nid].estado == Aceite;
  }

  method Test_UC15_RejeitarMantemEncomendaAoPrecoListado()
  {
    var sys, aid := PrepararContextoUC15();
    var _ /* _v70 */, _ /* _v71 */, nidOpt := sys.ProporPreco(""teresa"", aid, 100);
    assert nidOpt.Some?;
    var okR, errR := sys.RejeitarProposta(""antonio"", nidOpt.value);
    assert okR && errR == NgOk;
    assert sys.negociacoes[nidOpt.value].estado == Rejeitada;
    var eid := sys.CriarEncomendaPendente(""teresa"", aid, 1, 120);
    assert sys.encomendas[eid].precoAcordadoCentimos == sys.anuncios[aid].precoCentimos;
    assert sys.Valid();
  }

  method Test_UC15_DesistenciaDoComprador()
  {
    var sys, aid := PrepararContextoUC15();
    var _ /* _v72 */, _ /* _v73 */, nidOpt := sys.ProporPreco(""teresa"", aid, 100);
    assert nidOpt.Some?;
    var nid := nidOpt.value;
    var okC, errC := sys.EnviarContraproposta(""antonio"", nid, 110);
    assert okC && errC == NgOk;
    var okR, errR := sys.RetirarProposta(""teresa"", nid);
    assert okR && errR == NgOk;
    assert sys.negociacoes[nid].estado == Retirada;
    assert !NegociacaoAberta(sys.negociacoes[nid]);
    assert sys.Valid();
  }

  method Test_UC15_ValidacaoDePrecoTurnoESessao()
  {
    var sys, aid := PrepararContextoUC15();
    var proximaIdInicial := sys.proximaNegociacaoId;
    var okNeg, errNeg, _ /* _v74 */ := sys.ProporPreco(""teresa"", aid, -1);
    assert !okNeg && errNeg == NgPrecoInvalido;
    assert sys.negociacoes == map[];
    assert sys.proximaNegociacaoId == proximaIdInicial;
    var okSame, errSame, _ /* _v75 */ := sys.ProporPreco(""teresa"", aid, 120);
    assert !okSame && errSame == NgPrecoIgualAoAnuncio;
    assert sys.negociacoes == map[];
    assert sys.proximaNegociacaoId == proximaIdInicial;
    var okP, _ /* _v76 */, nidOpt := sys.ProporPreco(""teresa"", aid, 100);
    assert okP && nidOpt.Some?;
    var nid := nidOpt.value;
    var okDup, errDup, _ /* _v77 */ := sys.ProporPreco(""teresa"", aid, 90);
    var okTurn, errTurn := sys.EnviarContraproposta(""teresa"", nid, 95);
    assert !okDup && errDup == NgJaExisteNegociacaoAberta;
    assert !okTurn && errTurn == NgNaoEOTurno;
    sys.TerminarSessao(""teresa"");
    var okSession, errSession, _ /* _v78 */ := sys.ProporPreco(""teresa"", aid, 90);
    assert !okSession && errSession == NgSessaoNaoIniciada;
    assert sys.negociacoes[nid].estado == Aberta;
    assert sys.Valid();
  }

  method {:timeLimit 120} PrepararUtilizadoresUC10() returns (sys: WasteMeNot)
    ensures fresh(sys) && sys.Valid()
    ensures ""joao"" !in sys.utilizadores
    ensures ""antonio"" in sys.utilizadores && ""teresa"" in sys.utilizadores && ""rui"" in sys.utilizadores
    ensures sys.utilizadores[""antonio""].somaEstrelas == 0 && sys.utilizadores[""antonio""].totalAvaliacoes == 0
    ensures sys.utilizadores[""teresa""].somaEstrelas == 0 && sys.utilizadores[""teresa""].totalAvaliacoes == 0
    ensures sys.utilizadores[""rui""].somaEstrelas == 0 && sys.utilizadores[""rui""].totalAvaliacoes == 0
    ensures ""antonio"" in sys.sessoesAtivas && ""teresa"" in sys.sessoesAtivas && ""rui"" in sys.sessoesAtivas
    ensures sys.avaliacoes == map[]
  {
    sys := new WasteMeNot(10);
    sys.RegistarUtilizador(""antonio"", ""Antonio"", Produtor, ""Quinta do Vale"");
    sys.RegistarUtilizador(""teresa"", ""Teresa"", Comprador, """");
    sys.RegistarUtilizador(""rui"", ""Rui"", Transporte, """");
    sys.IniciarSessao(""antonio"");
    sys.IniciarSessao(""teresa"");
    sys.IniciarSessao(""rui"");
  }

  method {:timeLimit 200} PrepararContextoUC10(entregue: bool) returns (sys: WasteMeNot, eid: EncomendaId)
    ensures fresh(sys) && sys.Valid()
    ensures ""joao"" !in sys.utilizadores
    ensures eid in sys.encomendas
    ensures sys.encomendas[eid].estado == if entregue then Entregue else Confirmada
    ensures sys.encomendas[eid].compradorId == ""teresa""
    ensures sys.encomendas[eid].produtorId == ""antonio""
    ensures sys.encomendas[eid].transportadorId == Some(""rui"")
    ensures ""antonio"" in sys.utilizadores && ""teresa"" in sys.utilizadores && ""rui"" in sys.utilizadores
    ensures sys.utilizadores[""antonio""].somaEstrelas == 0 && sys.utilizadores[""antonio""].totalAvaliacoes == 0
    ensures sys.utilizadores[""teresa""].totalAvaliacoes == 0 && sys.utilizadores[""rui""].totalAvaliacoes == 0
    ensures sys.utilizadores[""teresa""].somaEstrelas == 0 && sys.utilizadores[""rui""].somaEstrelas == 0
    ensures ""antonio"" in sys.sessoesAtivas && ""teresa"" in sys.sessoesAtivas && ""rui"" in sys.sessoesAtivas
    ensures sys.avaliacoes == map[]
    decreases entregue
  {
    sys := PrepararUtilizadoresUC10();
    var _ /* _v79 */, _ /* _v80 */ := sys.ConfirmarOuCorrigirProdutoEQuantidade(""antonio"", ""laranjas"", 12);
    var _ /* _v81 */, _ /* _v82 */ := sys.DefinirPreco(""antonio"", 120);
    var _ /* _v83 */, _ /* _v84 */ := sys.DefinirRecolhaEValidade(""antonio"", NaQuinta, false, 0, 34);
    var okP, _ /* _v85 */, idOpt := sys.PublicarAnuncio(""antonio"", true);
    assert okP && idOpt.Some?;
    eid := sys.CriarEncomendaPendente(""teresa"", idOpt.value, 3, 120);
    sys.AtribuirTransportador(eid, ""rui"");
    sys.MarcarEncomendaConfirmada(eid);
    if entregue {
      sys.MarcarEncomendaEntregue(eid);
    }
  }

  method Test_UC10_Cenario1_FluxoPrincipal_AvaliarProdutor()
  {
    var sys, eid := PrepararContextoUC10(true);
    var ok, erro, avid := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 5, ""Fruta fresca e entrega pontual"");
    assert ok && erro == AvOk && avid.Some?;
    var av := sys.avaliacoes[avid.value];
    assert av.avaliadoId == ""antonio"" && av.avaliadorId == ""teresa"" && av.encomendaId == eid;
    assert av.notaEstrelas == 5;
    assert sys.utilizadores[""antonio""].somaEstrelas == 5;
    assert sys.utilizadores[""antonio""].totalAvaliacoes == 1;
    assert sys.utilizadores[""teresa""].totalAvaliacoes == 0 && sys.utilizadores[""rui""].totalAvaliacoes == 0;
  }

  method Test_UC10_Cenario2_Alternativa_AvaliarTransportador()
  {
    var sys, eid := PrepararContextoUC10(true);
    var ok1, _ /* _v86 */, avid1 := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 5, ""Fruta fresca"");
    var ok2, erro2, avid2 := sys.RegistarAvaliacao(""teresa"", ""rui"", eid, 4, """");
    assert ok1 && ok2 && erro2 == AvOk && avid1.Some? && avid2.Some?;
    assert avid1.value != avid2.value;
    assert sys.avaliacoes[avid2.value].avaliadoId == ""rui"";
    assert sys.avaliacoes[avid2.value].encomendaId == eid;
    assert sys.utilizadores[""rui""].somaEstrelas == 4 && sys.utilizadores[""rui""].totalAvaliacoes == 1;
    assert sys.utilizadores[""antonio""].somaEstrelas == 5 && sys.utilizadores[""antonio""].totalAvaliacoes == 1;
  }

  method Test_UC10_Cenario3_Alternativa_ProdutorAvaliaComprador()
  {
    var sys, eid := PrepararContextoUC10(true);
    var ok, erro, avid := sys.RegistarAvaliacao(""antonio"", ""teresa"", eid, 5, """");
    assert ok && erro == AvOk && avid.Some?;
    assert sys.avaliacoes[avid.value].avaliadoId == ""teresa"";
    assert sys.avaliacoes[avid.value].avaliadorId == ""antonio"";
    assert sys.utilizadores[""teresa""].somaEstrelas == 5 && sys.utilizadores[""teresa""].totalAvaliacoes == 1;
  }

  method Test_UC10_Cenario5_Excecao_DesistirAntesDeSubmeter()
  {
    var sys, eid := PrepararContextoUC10(true);
    assert sys.avaliacoes == map[];
    assert sys.utilizadores[""antonio""].totalAvaliacoes == 0;
  }

  method Test_UC10_Cenario6_Excecao_EncomendaNaoEntregue()
  {
    var sys, eid := PrepararContextoUC10(false);
    assert sys.encomendas[eid].estado == Confirmada;
    var ok, erro, avid := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 5, """");
    assert !ok && erro == AvEncomendaNaoEntregue && avid == None;
    assert sys.avaliacoes == map[];
    assert sys.utilizadores[""antonio""].totalAvaliacoes == 0;
    sys.MarcarEncomendaEntregue(eid);
    var ok2, erro2, _ /* _v87 */ := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 5, """");
    assert ok2 && erro2 == AvOk;
  }

  method Test_UC10_Cenario7_Excecao_AvaliacaoSemNotaValida()
  {
    var sys, eid := PrepararContextoUC10(true);
    var ok0, erro0, _ /* _v88 */ := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 0, """");
    var ok6, erro6, _ /* _v89 */ := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 6, """");
    assert !ok0 && erro0 == AvNotaInvalida;
    assert !ok6 && erro6 == AvNotaInvalida;
    assert sys.avaliacoes == map[];
    assert sys.utilizadores[""antonio""].somaEstrelas == 0 && sys.utilizadores[""antonio""].totalAvaliacoes == 0;
    var ok1, erro1, _ /* _v90 */ := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 1, """");
    assert ok1 && erro1 == AvOk;
  }

  method {:timeLimit 120} Test_UC10_Cenario8_Negativos_AutoDuplicadoNaoParticipanteSemSessao()
  {
    var sys, eid := PrepararContextoUC10(true);
    var okA, erroA, _ /* _v91 */ := sys.RegistarAvaliacao(""teresa"", ""teresa"", eid, 5, """");
    assert !okA && erroA == AvAutoAvaliacao;
    sys.RegistarUtilizador(""joao"", ""Joao"", Comprador, """");
    sys.IniciarSessao(""joao"");
    var okN, erroN, _ /* _v92 */ := sys.RegistarAvaliacao(""teresa"", ""joao"", eid, 5, """");
    assert !okN && erroN == AvNaoParticipante;
    var okN2, erroN2, _ /* _v93 */ := sys.RegistarAvaliacao(""joao"", ""antonio"", eid, 5, """");
    assert !okN2 && erroN2 == AvNaoParticipante;
    var okD1, _ /* _v94 */, avD1 := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 5, """");
    assert okD1 && avD1.Some?;
    assert avD1.value in sys.avaliacoes && sys.avaliacoes[avD1.value].encomendaId == eid && sys.avaliacoes[avD1.value].avaliadorId == ""teresa"" && sys.avaliacoes[avD1.value].avaliadoId == ""antonio"";
    assert sys.JaAvaliou(eid, ""teresa"", ""antonio"");
    var okD2, erroD2, _ /* _v95 */ := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 1, """");
    assert okD1 && !okD2 && erroD2 == AvDuplicada;
    assert sys.utilizadores[""antonio""].somaEstrelas == 5 && sys.utilizadores[""antonio""].totalAvaliacoes == 1;
    sys.TerminarSessao(""rui"");
    var okS, erroS, _ /* _v96 */ := sys.RegistarAvaliacao(""rui"", ""antonio"", eid, 4, """");
    assert !okS && erroS == AvSessaoNaoIniciada;
  }

  method Test_UC10_Cenario9_MediaCoerenteComVariasAvaliacoes()
  {
    var sys, eid := PrepararContextoUC10(true);
    var ok1, _ /* _v97 */, _ /* _v98 */ := sys.RegistarAvaliacao(""teresa"", ""antonio"", eid, 5, """");
    var ok2, _ /* _v99 */, _ /* _v100 */ := sys.RegistarAvaliacao(""rui"", ""antonio"", eid, 3, """");
    assert ok1 && ok2;
    var u := sys.utilizadores[""antonio""];
    assert u.somaEstrelas == 8 && u.totalAvaliacoes == 2;
    assert u.totalAvaliacoes <= u.somaEstrelas <= 5 * u.totalAvaliacoes;
  }

  method Main(_noArgsParameter: seq<seq<char>>)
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
    print ""Waste me Not (UC15 Negociar preco): todos os cenarios BDD executados e verificados!\n"";
    print ""Waste me Not (UC10 Avaliar): todos os cenarios BDD de UC10 executados e verificados!\n"";
    print ""Waste me Not (UC01 Criar Anuncio): todos os 14 cenarios BDD executados e verificados com sucesso!\n"";
  }

  type UtilizadorId = string

  type AnuncioId = int

  type EncomendaId = int

  type AvaliacaoId = int

  type NegociacaoId = int

  type Timestamp = int

  type Centimos = int

  datatype Option<T> = None | Some(value: T)

  datatype Papel = Produtor | Comprador | Transporte

  datatype EstadoConta = Ativa | Suspensa

  datatype ModoRecolha = NaQuinta | PontoEncontro(local: string)

  datatype EstadoAnuncio = PorEnviar | Ativo | Retirado | Expirado

  datatype EstadoEncomenda = Pendente | Confirmada | Recusada | Entregue | Cancelada

  datatype EstadoNegociacao = Aberta | Contraproposta | Aceite | Rejeitada | Retirada | Encomendada

  datatype SugestaoFoto = SemSugestao | Sugestao(produto: string, quantidadeKg: int)

  datatype Utilizador = Utilizador(id: UtilizadorId, nome: string, papel: Papel, estadoConta: EstadoConta, localQuinta: string, somaEstrelas: int, totalAvaliacoes: int)

  datatype RascunhoAnuncio = RascunhoAnuncio(produtorId: UtilizadorId, temFoto: bool, produto: Option<string>, quantidadeKg: Option<int>, precoCentimos: Option<Centimos>, modoRecolha: Option<ModoRecolha>, permiteEntrega: bool, taxaEntregaCentimos: Centimos, disponivelAte: Option<Timestamp>)

  datatype Anuncio = Anuncio(id: AnuncioId, produtorId: UtilizadorId, temFoto: bool, produto: string, quantidadeInicialKg: int, qtdDisponivelKg: int, precoCentimos: Centimos, localRecolhaPublico: string, modoRecolha: ModoRecolha, permiteEntrega: bool, taxaEntregaCentimos: Centimos, disponivelAte: Timestamp, estado: EstadoAnuncio)

  datatype Encomenda = Encomenda(id: EncomendaId, anuncioId: AnuncioId, compradorId: UtilizadorId, produtorId: UtilizadorId, transportadorId: Option<UtilizadorId>, qtdReservadaKg: int, precoAcordadoCentimos: Centimos, estado: EstadoEncomenda)

  datatype Avaliacao = Avaliacao(id: AvaliacaoId, encomendaId: EncomendaId, avaliadorId: UtilizadorId, avaliadoId: UtilizadorId, notaEstrelas: int, comentario: string)

  datatype Negociacao = Negociacao(id: NegociacaoId, anuncioId: AnuncioId, compradorId: UtilizadorId, produtorId: UtilizadorId, precoInicialCentimos: Centimos, precoPropostoCentimos: Centimos, ultimoProponenteId: UtilizadorId, estado: EstadoNegociacao)

  datatype ErroAnuncio = SemErro | SessaoNaoIniciada | UtilizadorNaoProdutor | ContaSuspensa | FotografiaSemUtilidade | ProdutoInvalido | QuantidadeInvalida | PrecoInvalido | LocalRecolhaInvalido | TaxaEntregaInvalida | DataLimiteInvalida | RascunhoIncompleto | AnuncioInexistente | NaoEProprietario | EstadoAnuncioInvalido | RascunhoExpirado | EncomendasAtivasExistentes

  datatype ErroAvaliacao = AvOk | AvSessaoNaoIniciada | AvEncomendaInexistente | AvEncomendaNaoEntregue | AvNaoParticipante | AvAutoAvaliacao | AvNotaInvalida | AvDuplicada

  datatype ErroNegociacao = NgOk | NgSessaoNaoIniciada | NgUtilizadorNaoComprador | NgUtilizadorNaoProdutor | NgAnuncioInexistente | NgAnuncioIndisponivel | NgPrecoInvalido | NgPrecoIgualAoAnuncio | NgJaExisteNegociacaoAberta | NgNegociacaoInexistente | NgNegociacaoFechada | NgNaoParticipante | NgNaoEOTurno | NgPrecoIgualAoAtual | NgNegociacaoNaoAceite | NgQuantidadeInvalida | NgStockInsuficiente

  class WasteMeNot {
    var relogioAtual: Timestamp
    var proximoAnuncioId: AnuncioId
    var proximaEncomendaId: EncomendaId
    var proximaAvaliacaoId: AvaliacaoId
    var proximaNegociacaoId: NegociacaoId
    var utilizadores: map<UtilizadorId, Utilizador>
    var sessoesAtivas: set<UtilizadorId>
    var anuncios: map<AnuncioId, Anuncio>
    var ordemAnuncios: seq<AnuncioId>
    var rascunhos: map<UtilizadorId, RascunhoAnuncio>
    var encomendas: map<EncomendaId, Encomenda>
    var avaliacoes: map<AvaliacaoId, Avaliacao>
    var negociacoes: map<NegociacaoId, Negociacao>

    ghost predicate Valid()
      reads this
      decreases {this}
    {
      relogioAtual >= 0 &&
      proximoAnuncioId >= 0 &&
      proximaEncomendaId >= 0 &&
      proximaAvaliacaoId >= 0 &&
      proximaNegociacaoId >= 0 &&
      (forall uid: seq<char> {:trigger utilizadores[uid]} {:trigger uid in utilizadores} :: 
        (uid in utilizadores ==>
          utilizadores[uid].id == uid) &&
        (uid in utilizadores ==>
          |utilizadores[uid].nome| > 0) &&
        (uid in utilizadores ==>
          utilizadores[uid].papel == Produtor ==>
            |utilizadores[uid].localQuinta| > 0) &&
        (uid in utilizadores ==>
          utilizadores[uid].totalAvaliacoes >= 0) &&
        (uid in utilizadores ==>
          utilizadores[uid].totalAvaliacoes <= utilizadores[uid].somaEstrelas) &&
        (uid in utilizadores ==>
          utilizadores[uid].somaEstrelas <= 5 * utilizadores[uid].totalAvaliacoes)) &&
      (forall uid: seq<char> {:trigger utilizadores[uid]} {:trigger uid in utilizadores} {:trigger uid in sessoesAtivas} :: 
        (uid in sessoesAtivas ==>
          uid in utilizadores) &&
        (uid in sessoesAtivas ==>
          utilizadores[uid].estadoConta == Ativa)) &&
      (forall aid: int {:trigger anuncios[aid]} {:trigger aid in anuncios} :: 
        aid in anuncios ==>
          ghost var a: Anuncio := anuncios[aid]; a.id == aid && 0 <= aid < proximoAnuncioId && a.produtorId in utilizadores && utilizadores[a.produtorId].papel == Produtor && ProdutoValido(a.produto) && QuantidadeValida(a.quantidadeInicialKg) && 0 <= a.qtdDisponivelKg <= a.quantidadeInicialKg && PrecoValido(a.precoCentimos) && a.localRecolhaPublico == ResolverLocalRecolha(a.modoRecolha, utilizadores[a.produtorId].localQuinta) && ModoRecolhaValido(a.modoRecolha, utilizadores[a.produtorId].localQuinta) && TaxaEntregaValida(a.permiteEntrega, a.taxaEntregaCentimos) && a.disponivelAte > 0 && (a.estado == Ativo ==> a.disponivelAte > relogioAtual)) &&
      (forall i: int {:trigger ordemAnuncios[i]} :: 
        0 <= i < |ordemAnuncios| ==>
          ordemAnuncios[i] in anuncios) &&
      (forall aid: int {:trigger aid in ordemAnuncios} {:trigger aid in anuncios} :: 
        aid in anuncios ==>
          aid in ordemAnuncios) &&
      (forall i: int, j: int {:trigger ordemAnuncios[j], ordemAnuncios[i]} :: 
        0 <= i < j < |ordemAnuncios| ==>
          ordemAnuncios[i] != ordemAnuncios[j]) &&
      (forall pid: seq<char> {:trigger utilizadores[pid]} {:trigger pid in utilizadores} {:trigger rascunhos[pid]} {:trigger pid in rascunhos} :: 
        pid in rascunhos ==>
          ghost var r: RascunhoAnuncio := rascunhos[pid]; r.produtorId == pid && pid in utilizadores && utilizadores[pid].papel == Produtor && (r.produto.Some? ==> ProdutoValido(r.produto.value)) && (r.quantidadeKg.Some? ==> QuantidadeValida(r.quantidadeKg.value)) && (r.precoCentimos.Some? ==> PrecoValido(r.precoCentimos.value)) && (r.modoRecolha.Some? ==> ModoRecolhaValido(r.modoRecolha.value, utilizadores[pid].localQuinta)) && TaxaEntregaValida(r.permiteEntrega, r.taxaEntregaCentimos)) &&
      (forall eid: int {:trigger encomendas[eid]} {:trigger eid in encomendas} :: 
        eid in encomendas ==>
          ghost var e: Encomenda := encomendas[eid]; e.id == eid && 0 <= eid < proximaEncomendaId && e.anuncioId in anuncios && e.compradorId in utilizadores && utilizadores[e.compradorId].papel == Comprador && e.produtorId == anuncios[e.anuncioId].produtorId && (e.transportadorId.Some? ==> e.transportadorId.value in utilizadores && utilizadores[e.transportadorId.value].papel == Transporte) && QuantidadeValida(e.qtdReservadaKg) && PrecoValido(e.precoAcordadoCentimos)) &&
      (forall avid: int {:trigger avaliacoes[avid]} {:trigger avid in avaliacoes} :: 
        avid in avaliacoes ==>
          ghost var av: Avaliacao := avaliacoes[avid]; av.id == avid && 0 <= avid < proximaAvaliacaoId && av.encomendaId in encomendas && encomendas[av.encomendaId].estado == Entregue && av.avaliadorId in utilizadores && av.avaliadoId in utilizadores && av.avaliadorId != av.avaliadoId && ParticipouNaEncomenda(av.avaliadorId, encomendas[av.encomendaId]) && ParticipouNaEncomenda(av.avaliadoId, encomendas[av.encomendaId]) && NotaEstrelasValida(av.notaEstrelas)) &&
      (forall av1: int, av2: int {:trigger avaliacoes[av2], avaliacoes[av1]} {:trigger avaliacoes[av2], av1 in avaliacoes} {:trigger avaliacoes[av1], av2 in avaliacoes} {:trigger av2 in avaliacoes, av1 in avaliacoes} :: 
        av1 in avaliacoes &&
        av2 in avaliacoes &&
        av1 != av2 ==>
          !(avaliacoes[av1].encomendaId == avaliacoes[av2].encomendaId && avaliacoes[av1].avaliadorId == avaliacoes[av2].avaliadorId && avaliacoes[av1].avaliadoId == avaliacoes[av2].avaliadoId)) &&
      (forall nid: int {:trigger negociacoes[nid]} {:trigger nid in negociacoes} :: 
        nid in negociacoes ==>
          ghost var n: Negociacao := negociacoes[nid]; n.id == nid && 0 <= nid < proximaNegociacaoId && n.anuncioId in anuncios && n.compradorId in utilizadores && utilizadores[n.compradorId].papel == Comprador && n.produtorId == anuncios[n.anuncioId].produtorId && (n.ultimoProponenteId == n.compradorId || n.ultimoProponenteId == n.produtorId) && PrecoValido(n.precoInicialCentimos) && PrecoValido(n.precoPropostoCentimos)) &&
      forall n1: int, n2: int {:trigger negociacoes[n2], negociacoes[n1]} {:trigger negociacoes[n2], n1 in negociacoes} {:trigger negociacoes[n1], n2 in negociacoes} {:trigger n2 in negociacoes, n1 in negociacoes} :: 
        n1 in negociacoes &&
        n2 in negociacoes &&
        n1 != n2 &&
        NegociacaoAberta(negociacoes[n1]) &&
        NegociacaoAberta(negociacoes[n2]) ==>
          !(negociacoes[n1].anuncioId == negociacoes[n2].anuncioId && negociacoes[n1].compradorId == negociacoes[n2].compradorId)
    }

    predicate ProdutorAutenticado(uid: UtilizadorId)
      reads this
      decreases {this}, uid
    {
      uid in utilizadores &&
      uid in sessoesAtivas &&
      utilizadores[uid].estadoConta == Ativa &&
      utilizadores[uid].papel == Produtor
    }

    predicate TemEncomendasAtivas(aid: AnuncioId)
      reads this
      decreases {this}, aid
    {
      exists eid: int {:trigger encomendas[eid]} {:trigger eid in encomendas} :: 
        eid in encomendas &&
        encomendas[eid].anuncioId == aid &&
        EncomendaAtiva(encomendas[eid])
    }

    constructor (horaInicial: Timestamp)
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
      decreases horaInicial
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

    method RegistarUtilizador(uid: UtilizadorId, nome: string, papel: Papel, localQuinta: string)
      requires Valid()
      requires uid !in utilizadores
      requires |nome| > 0
      requires papel == Produtor ==> |localQuinta| > 0
      modifies this
      ensures Valid()
      ensures utilizadores == old(utilizadores)[uid := Utilizador(uid, nome, papel, Ativa, localQuinta, 0, 0)]
      ensures relogioAtual == old(relogioAtual)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      decreases uid, nome, papel, localQuinta
    {
      utilizadores := utilizadores[uid := Utilizador(uid, nome, papel, Ativa, localQuinta, 0, 0)];
    }

    method IniciarSessao(uid: UtilizadorId)
      requires Valid()
      requires uid in utilizadores && utilizadores[uid].estadoConta == Ativa
      modifies this
      ensures Valid()
      ensures uid in sessoesAtivas
      ensures sessoesAtivas == old(sessoesAtivas) + {uid}
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      decreases uid
    {
      sessoesAtivas := sessoesAtivas + {uid};
    }

    method TerminarSessao(uid: UtilizadorId)
      requires Valid()
      modifies this
      ensures Valid()
      ensures uid !in sessoesAtivas
      ensures sessoesAtivas == old(sessoesAtivas) - {uid}
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      decreases uid
    {
      sessoesAtivas := sessoesAtivas - {uid};
    }

    method {:timeLimit 120} CriarEncomendaPendente(compradorId: UtilizadorId, anuncioId: AnuncioId, qtdKg: int, precoAcordado: Centimos)
        returns (eid: EncomendaId)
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
      ensures encomendas == old(encomendas)[eid := Encomenda(eid, anuncioId, compradorId, old(anuncios)[anuncioId].produtorId, None, qtdKg, precoAcordado, Pendente)]
      ensures TemEncomendasAtivas(anuncioId)
      ensures anuncios == old(anuncios)[anuncioId := old(anuncios)[anuncioId].(qtdDisponivelKg := old(anuncios)[anuncioId].qtdDisponivelKg - qtdKg)]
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
      decreases compradorId, anuncioId, qtdKg, precoAcordado
    {
      var a := anuncios[anuncioId];
      eid := proximaEncomendaId;
      proximaEncomendaId := proximaEncomendaId + 1;
      var novoAnuncio := a.(qtdDisponivelKg := a.qtdDisponivelKg - qtdKg);
      anuncios := anuncios[anuncioId := novoAnuncio];
      encomendas := encomendas[eid := Encomenda(eid, anuncioId, compradorId, a.produtorId, None, qtdKg, precoAcordado, Pendente)];
      assert eid in encomendas && encomendas[eid].anuncioId == anuncioId && EncomendaAtiva(encomendas[eid]);
    }

    function VerificarProdutorAutenticado(uid: UtilizadorId): ErroAnuncio
      reads this
      decreases {this}, uid
    {
      if uid !in utilizadores then
        SessaoNaoIniciada
      else if utilizadores[uid].estadoConta != Ativa then
        ContaSuspensa
      else if uid !in sessoesAtivas then
        SessaoNaoIniciada
      else if utilizadores[uid].papel != Produtor then
        UtilizadorNaoProdutor
      else
        SemErro
    }

    method AplicarSugestaoFoto(produtorId: UtilizadorId, sugestao: SugestaoFoto)
        returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==> !ok && erro == VerificarProdutorAutenticado(produtorId) && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && (sugestao.SemSugestao? || !ProdutoValido(sugestao.produto) || !QuantidadeValida(sugestao.quantidadeKg)) ==> !ok && erro == FotografiaSemUtilidade && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && sugestao.Sugestao? && ProdutoValido(sugestao.produto) && QuantidadeValida(sugestao.quantidadeKg) ==> ok && erro == SemErro && rascunhos == old(rascunhos)[produtorId := (if produtorId in old(rascunhos) then old(rascunhos)[produtorId] else RascunhoVazio(produtorId)).(temFoto := true, produto := Some(sugestao.produto), quantidadeKg := Some(sugestao.quantidadeKg))]
      ensures forall p: seq<char> {:trigger old(rascunhos)[p]} {:trigger rascunhos[p]} {:trigger p in rascunhos} {:trigger p in old(rascunhos)} :: (p in old(rascunhos) && p != produtorId ==> p in rascunhos) && (p in old(rascunhos) && p != produtorId ==> rascunhos[p] == old(rascunhos)[p])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      decreases produtorId, sugestao
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId);
      }
      match sugestao {
        case {:split false} SemSugestao() =>
          return false, FotografiaSemUtilidade;
        case {:split false} Sugestao(prod, qtd) =>
          if !ProdutoValido(prod) || !QuantidadeValida(qtd) {
            return false, FotografiaSemUtilidade;
          }
          var base := if produtorId in rascunhos then rascunhos[produtorId] else RascunhoVazio(produtorId);
          var atualizado := base.(temFoto := true, produto := Some(prod), quantidadeKg := Some(qtd));
          rascunhos := rascunhos[produtorId := atualizado];
          return true, SemErro;
      }
    }

    method ConfirmarOuCorrigirProdutoEQuantidade(produtorId: UtilizadorId, produto: string, quantidadeKg: int)
        returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==> !ok && erro == VerificarProdutorAutenticado(produtorId) && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && !ProdutoValido(produto) ==> !ok && erro == ProdutoInvalido && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && ProdutoValido(produto) && !QuantidadeValida(quantidadeKg) ==> !ok && erro == QuantidadeInvalida && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && ProdutoValido(produto) && QuantidadeValida(quantidadeKg) ==> ok && erro == SemErro && rascunhos == old(rascunhos)[produtorId := (if produtorId in old(rascunhos) then old(rascunhos)[produtorId] else RascunhoVazio(produtorId)).(produto := Some(produto), quantidadeKg := Some(quantidadeKg))]
      ensures forall p: seq<char> {:trigger old(rascunhos)[p]} {:trigger rascunhos[p]} {:trigger p in rascunhos} {:trigger p in old(rascunhos)} :: (p in old(rascunhos) && p != produtorId ==> p in rascunhos) && (p in old(rascunhos) && p != produtorId ==> rascunhos[p] == old(rascunhos)[p])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      decreases produtorId, produto, quantidadeKg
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
      var atualizado := base.(produto := Some(produto), quantidadeKg := Some(quantidadeKg));
      rascunhos := rascunhos[produtorId := atualizado];
      return true, SemErro;
    }

    method DefinirPreco(produtorId: UtilizadorId, precoCentimos: Centimos)
        returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==> !ok && erro == VerificarProdutorAutenticado(produtorId) && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && !PrecoValido(precoCentimos) ==> !ok && erro == PrecoInvalido && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && PrecoValido(precoCentimos) ==> ok && erro == SemErro && (EOfertaGratuita(precoCentimos) <==> precoCentimos == 0) && rascunhos == old(rascunhos)[produtorId := (if produtorId in old(rascunhos) then old(rascunhos)[produtorId] else RascunhoVazio(produtorId)).(precoCentimos := Some(precoCentimos))]
      ensures forall p: seq<char> {:trigger old(rascunhos)[p]} {:trigger rascunhos[p]} {:trigger p in rascunhos} {:trigger p in old(rascunhos)} :: (p in old(rascunhos) && p != produtorId ==> p in rascunhos) && (p in old(rascunhos) && p != produtorId ==> rascunhos[p] == old(rascunhos)[p])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      decreases produtorId, precoCentimos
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

    method DefinirRecolhaEValidade(produtorId: UtilizadorId, modo: ModoRecolha, permiteEntrega: bool, taxaEntregaCentimos: Centimos, disponivelAte: Timestamp)
        returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==> !ok && erro == VerificarProdutorAutenticado(produtorId) && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && !ModoRecolhaValido(modo, utilizadores[produtorId].localQuinta) ==> !ok && erro == LocalRecolhaInvalido && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && ModoRecolhaValido(modo, utilizadores[produtorId].localQuinta) && !TaxaEntregaValida(permiteEntrega, taxaEntregaCentimos) ==> !ok && erro == TaxaEntregaInvalida && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && ModoRecolhaValido(modo, utilizadores[produtorId].localQuinta) && TaxaEntregaValida(permiteEntrega, taxaEntregaCentimos) && !DataLimiteValida(disponivelAte, relogioAtual) ==> !ok && erro == DataLimiteInvalida && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && ModoRecolhaValido(modo, utilizadores[produtorId].localQuinta) && TaxaEntregaValida(permiteEntrega, taxaEntregaCentimos) && DataLimiteValida(disponivelAte, relogioAtual) ==> ok && erro == SemErro && rascunhos == old(rascunhos)[produtorId := (if produtorId in old(rascunhos) then old(rascunhos)[produtorId] else RascunhoVazio(produtorId)).(modoRecolha := Some(modo), permiteEntrega := permiteEntrega, taxaEntregaCentimos := taxaEntregaCentimos, disponivelAte := Some(disponivelAte))]
      ensures forall p: seq<char> {:trigger old(rascunhos)[p]} {:trigger rascunhos[p]} {:trigger p in rascunhos} {:trigger p in old(rascunhos)} :: (p in old(rascunhos) && p != produtorId ==> p in rascunhos) && (p in old(rascunhos) && p != produtorId ==> rascunhos[p] == old(rascunhos)[p])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      decreases produtorId, modo, permiteEntrega, taxaEntregaCentimos, disponivelAte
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
      var atualizado := base.(modoRecolha := Some(modo), permiteEntrega := permiteEntrega, taxaEntregaCentimos := taxaEntregaCentimos, disponivelAte := Some(disponivelAte));
      rascunhos := rascunhos[produtorId := atualizado];
      return true, SemErro;
    }

    method PublicarAnuncio(produtorId: UtilizadorId, temRede: bool)
        returns (ok: bool, erro: ErroAnuncio, anuncioId: Option<AnuncioId>)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==> !ok && erro == VerificarProdutorAutenticado(produtorId) && anuncioId == None && anuncios == old(anuncios) && ordemAnuncios == old(ordemAnuncios) && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && (produtorId !in old(rascunhos) || !CamposRascunhoPreenchidos(old(rascunhos)[produtorId])) ==> !ok && erro == RascunhoIncompleto && anuncioId == None && anuncios == old(anuncios) && ordemAnuncios == old(ordemAnuncios) && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && produtorId in old(rascunhos) && CamposRascunhoPreenchidos(old(rascunhos)[produtorId]) && !DataLimiteValida(old(rascunhos)[produtorId].disponivelAte.value, relogioAtual) ==> !ok && erro == DataLimiteInvalida && anuncioId == None && anuncios == old(anuncios) && ordemAnuncios == old(ordemAnuncios) && rascunhos == old(rascunhos)
      ensures ProdutorAutenticado(produtorId) && produtorId in old(rascunhos) && RascunhoCompletoEValido(old(rascunhos)[produtorId], utilizadores[produtorId], relogioAtual) ==> var r: RascunhoAnuncio := old(rascunhos)[produtorId]; var id: AnuncioId := old(proximoAnuncioId); ok && erro == SemErro && anuncioId == Some(id) && id !in old(anuncios) && id in anuncios && proximoAnuncioId == old(proximoAnuncioId) + 1 && ordemAnuncios == old(ordemAnuncios) + [id] && produtorId !in rascunhos && anuncios[id].id == id && anuncios[id].produtorId == produtorId && anuncios[id].temFoto == r.temFoto && anuncios[id].produto == r.produto.value && anuncios[id].quantidadeInicialKg == r.quantidadeKg.value && anuncios[id].qtdDisponivelKg == r.quantidadeKg.value && anuncios[id].precoCentimos == r.precoCentimos.value && anuncios[id].modoRecolha == r.modoRecolha.value && anuncios[id].localRecolhaPublico == ResolverLocalRecolha(r.modoRecolha.value, utilizadores[produtorId].localQuinta) && anuncios[id].permiteEntrega == r.permiteEntrega && anuncios[id].taxaEntregaCentimos == r.taxaEntregaCentimos && anuncios[id].disponivelAte == r.disponivelAte.value && (temRede ==> anuncios[id].estado == Ativo && AnuncioVisivelACompradores(anuncios[id], relogioAtual)) && (!temRede ==> anuncios[id].estado == PorEnviar && !AnuncioVisivelACompradores(anuncios[id], relogioAtual))
      ensures forall k: int {:trigger old(anuncios)[k]} {:trigger anuncios[k]} {:trigger k in anuncios} {:trigger k in old(anuncios)} :: (k in old(anuncios) ==> k in anuncios) && (k in old(anuncios) ==> anuncios[k] == old(anuncios)[k])
      ensures forall p: seq<char> {:trigger old(rascunhos)[p]} {:trigger rascunhos[p]} {:trigger p in rascunhos} {:trigger p in old(rascunhos)} :: (p in old(rascunhos) && p != produtorId ==> p in rascunhos) && (p in old(rascunhos) && p != produtorId ==> rascunhos[p] == old(rascunhos)[p])
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      decreases produtorId, temRede
    {
      if !ProdutorAutenticado(produtorId) {
        return false, VerificarProdutorAutenticado(produtorId), None;
      }
      if produtorId !in rascunhos {
        return false, RascunhoIncompleto, None;
      }
      var r := rascunhos[produtorId];
      var u := utilizadores[produtorId];
      if r.produto.None? || r.quantidadeKg.None? || r.precoCentimos.None? || r.modoRecolha.None? || r.disponivelAte.None? {
        return false, RascunhoIncompleto, None;
      }
      if !DataLimiteValida(r.disponivelAte.value, relogioAtual) {
        return false, DataLimiteInvalida, None;
      }
      if !RascunhoCompletoEValido(r, u, relogioAtual) {
        return false, RascunhoIncompleto, None;
      }
      var id := proximoAnuncioId;
      proximoAnuncioId := proximoAnuncioId + 1;
      var estadoInicial := if temRede then Ativo else PorEnviar;
      var localPublico := ResolverLocalRecolha(r.modoRecolha.value, u.localQuinta);
      var novoAnuncio := Anuncio(id, produtorId, r.temFoto, r.produto.value, r.quantidadeKg.value, r.quantidadeKg.value, r.precoCentimos.value, localPublico, r.modoRecolha.value, r.permiteEntrega, r.taxaEntregaCentimos, r.disponivelAte.value, estadoInicial);
      anuncios := anuncios[id := novoAnuncio];
      ordemAnuncios := ordemAnuncios + [id];
      rascunhos := rascunhos - {produtorId};
      return true, SemErro, Some(id);
    }

    method SincronizarAnuncioOffline(produtorId: UtilizadorId, anuncioId: AnuncioId)
        returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==> !ok && erro == VerificarProdutorAutenticado(produtorId) && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId !in old(anuncios) ==> !ok && erro == AnuncioInexistente && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId != produtorId ==> !ok && erro == NaoEProprietario && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId == produtorId && old(anuncios)[anuncioId].estado != PorEnviar ==> !ok && erro == EstadoAnuncioInvalido && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId == produtorId && old(anuncios)[anuncioId].estado == PorEnviar && !DataLimiteValida(old(anuncios)[anuncioId].disponivelAte, relogioAtual) ==> !ok && erro == RascunhoExpirado && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId == produtorId && old(anuncios)[anuncioId].estado == PorEnviar && DataLimiteValida(old(anuncios)[anuncioId].disponivelAte, relogioAtual) ==> ok && erro == SemErro && anuncioId in anuncios && anuncios[anuncioId] == old(anuncios)[anuncioId].(estado := Ativo) && (anuncios[anuncioId].qtdDisponivelKg > 0 ==> AnuncioVisivelACompradores(anuncios[anuncioId], relogioAtual))
      ensures forall k: int {:trigger old(anuncios)[k]} {:trigger anuncios[k]} {:trigger k in anuncios} {:trigger k in old(anuncios)} :: (k in old(anuncios) && k != anuncioId ==> k in anuncios) && (k in old(anuncios) && k != anuncioId ==> anuncios[k] == old(anuncios)[k])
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
      decreases produtorId, anuncioId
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

    method DescartarAnuncioOffline(produtorId: UtilizadorId, anuncioId: AnuncioId)
        returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==> !ok && erro == VerificarProdutorAutenticado(produtorId) && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId !in old(anuncios) ==> !ok && erro == AnuncioInexistente && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId != produtorId ==> !ok && erro == NaoEProprietario && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId == produtorId && old(anuncios)[anuncioId].estado != PorEnviar ==> !ok && erro == EstadoAnuncioInvalido && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId == produtorId && old(anuncios)[anuncioId].estado == PorEnviar ==> ok && erro == SemErro && anuncioId in anuncios && anuncios[anuncioId] == old(anuncios)[anuncioId].(estado := Retirado) && !AnuncioVisivelACompradores(anuncios[anuncioId], relogioAtual)
      ensures forall k: int {:trigger old(anuncios)[k]} {:trigger anuncios[k]} {:trigger k in anuncios} {:trigger k in old(anuncios)} :: (k in old(anuncios) && k != anuncioId ==> k in anuncios) && (k in old(anuncios) && k != anuncioId ==> anuncios[k] == old(anuncios)[k])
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
      decreases produtorId, anuncioId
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

    method RetirarAnuncio(produtorId: UtilizadorId, anuncioId: AnuncioId)
        returns (ok: bool, erro: ErroAnuncio)
      requires Valid()
      modifies this
      ensures Valid()
      ensures !ProdutorAutenticado(produtorId) ==> !ok && erro == VerificarProdutorAutenticado(produtorId) && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId !in old(anuncios) ==> !ok && erro == AnuncioInexistente && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId != produtorId ==> !ok && erro == NaoEProprietario && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId == produtorId && old(anuncios)[anuncioId].estado != Ativo ==> !ok && erro == EstadoAnuncioInvalido && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId == produtorId && old(anuncios)[anuncioId].estado == Ativo && old(TemEncomendasAtivas(anuncioId)) ==> !ok && erro == EncomendasAtivasExistentes && anuncios == old(anuncios)
      ensures ProdutorAutenticado(produtorId) && anuncioId in old(anuncios) && old(anuncios)[anuncioId].produtorId == produtorId && old(anuncios)[anuncioId].estado == Ativo && !old(TemEncomendasAtivas(anuncioId)) ==> ok && erro == SemErro && anuncioId in anuncios && anuncios[anuncioId] == old(anuncios)[anuncioId].(estado := Retirado) && !AnuncioVisivelACompradores(anuncios[anuncioId], relogioAtual)
      ensures forall k: int {:trigger old(anuncios)[k]} {:trigger anuncios[k]} {:trigger k in anuncios} {:trigger k in old(anuncios)} :: (k in old(anuncios) && k != anuncioId ==> k in anuncios) && (k in old(anuncios) && k != anuncioId ==> anuncios[k] == old(anuncios)[k])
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
      decreases produtorId, anuncioId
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

    method {:timeLimit 120} AvancarRelogioEExpirar(horas: int)
      requires Valid()
      requires horas >= 0
      modifies this
      ensures Valid()
      ensures relogioAtual == old(relogioAtual) + horas
      ensures anuncios.Keys == old(anuncios).Keys
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures forall aid: int {:trigger anuncios[aid]} {:trigger old(anuncios)[aid]} {:trigger aid in old(anuncios)} :: aid in old(anuncios) ==> if old(anuncios)[aid].estado == Ativo && old(anuncios)[aid].disponivelAte <= relogioAtual then anuncios[aid] == old(anuncios)[aid].(estado := Expirado) else anuncios[aid] == old(anuncios)[aid]
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures negociacoes == old(negociacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      decreases horas
    {
      relogioAtual := relogioAtual + horas;
      var i := 0;
      while i < |ordemAnuncios|
        invariant 0 <= i <= |ordemAnuncios|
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
        invariant anuncios.Keys == old(anuncios).Keys
        invariant ordemAnuncios == old(ordemAnuncios)
        invariant forall k: int {:trigger ordemAnuncios[k]} :: 0 <= k < i ==> var aid: int := ordemAnuncios[k]; if old(anuncios)[aid].estado == Ativo && old(anuncios)[aid].disponivelAte <= relogioAtual then anuncios[aid] == old(anuncios)[aid].(estado := Expirado) else anuncios[aid] == old(anuncios)[aid]
        invariant forall k: int {:trigger ordemAnuncios[k]} :: i <= k < |ordemAnuncios| ==> anuncios[ordemAnuncios[k]] == old(anuncios)[ordemAnuncios[k]]
        decreases |ordemAnuncios| - i
      {
        var aid := ordemAnuncios[i];
        var a := anuncios[aid];
        if a.estado == Ativo && a.disponivelAte <= relogioAtual {
          anuncios := anuncios[aid := a.(estado := Expirado)];
        }
        i := i + 1;
      }
      assert forall aid: int {:trigger aid in old(anuncios)} :: aid in old(anuncios) ==> exists k: int {:trigger ordemAnuncios[k]} :: 0 <= k < |ordemAnuncios| && ordemAnuncios[k] == aid;
    }

    method ListarAnunciosVisiveis() returns (visiveis: seq<AnuncioId>)
      requires Valid()
      ensures forall id: int {:trigger anuncios[id]} {:trigger id in anuncios} {:trigger id in visiveis} :: (id in visiveis ==> id in anuncios) && (id in visiveis ==> AnuncioVisivelACompradores(anuncios[id], relogioAtual))
      ensures forall id: int {:trigger id in visiveis} {:trigger anuncios[id]} {:trigger id in anuncios} :: id in anuncios && AnuncioVisivelACompradores(anuncios[id], relogioAtual) ==> id in visiveis
    {
      visiveis := [];
      var i := 0;
      while i < |ordemAnuncios|
        invariant 0 <= i <= |ordemAnuncios|
        invariant forall id: int {:trigger anuncios[id]} {:trigger id in anuncios} {:trigger id in visiveis} :: (id in visiveis ==> id in anuncios) && (id in visiveis ==> AnuncioVisivelACompradores(anuncios[id], relogioAtual))
        invariant forall k: int {:trigger ordemAnuncios[k]} :: 0 <= k < i && AnuncioVisivelACompradores(anuncios[ordemAnuncios[k]], relogioAtual) ==> ordemAnuncios[k] in visiveis
        decreases |ordemAnuncios| - i
      {
        var aid := ordemAnuncios[i];
        if AnuncioVisivelACompradores(anuncios[aid], relogioAtual) {
          visiveis := visiveis + [aid];
        }
        i := i + 1;
      }
      assert forall id: int {:trigger id in anuncios} :: id in anuncios ==> exists k: int {:trigger ordemAnuncios[k]} :: 0 <= k < |ordemAnuncios| && ordemAnuncios[k] == id;
    }

    predicate JaAvaliou(eid: EncomendaId, avaliadorId: UtilizadorId, avaliadoId: UtilizadorId)
      reads this
      decreases {this}, eid, avaliadorId, avaliadoId
    {
      exists avid: int {:trigger avaliacoes[avid]} {:trigger avid in avaliacoes} :: 
        avid in avaliacoes &&
        avaliacoes[avid].encomendaId == eid &&
        avaliacoes[avid].avaliadorId == avaliadorId &&
        avaliacoes[avid].avaliadoId == avaliadoId
    }

    function DiagnosticoAvaliacao(avaliadorId: UtilizadorId, avaliadoId: UtilizadorId, eid: EncomendaId, nota: int): ErroAvaliacao
      reads this
      decreases {this}, avaliadorId, avaliadoId, eid, nota
    {
      if avaliadorId !in sessoesAtivas then
        AvSessaoNaoIniciada
      else if eid !in encomendas then
        AvEncomendaInexistente
      else if encomendas[eid].estado != Entregue then
        AvEncomendaNaoEntregue
      else if !ParticipouNaEncomenda(avaliadorId, encomendas[eid]) || !ParticipouNaEncomenda(avaliadoId, encomendas[eid]) then
        AvNaoParticipante
      else if avaliadorId == avaliadoId then
        AvAutoAvaliacao
      else if !NotaEstrelasValida(nota) then
        AvNotaInvalida
      else if JaAvaliou(eid, avaliadorId, avaliadoId) then
        AvDuplicada
      else
        AvOk
    }

    method AtribuirTransportador(eid: EncomendaId, tid: UtilizadorId)
      requires Valid()
      requires eid in encomendas && EncomendaAtiva(encomendas[eid])
      requires encomendas[eid].transportadorId.None?
      requires tid in utilizadores && utilizadores[tid].papel == Transporte
      modifies this
      ensures Valid()
      ensures encomendas == old(encomendas)[eid := old(encomendas)[eid].(transportadorId := Some(tid))]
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
      decreases eid, tid
    {
      encomendas := encomendas[eid := encomendas[eid].(transportadorId := Some(tid))];
    }

    method MarcarEncomendaConfirmada(eid: EncomendaId)
      requires Valid()
      requires eid in encomendas && encomendas[eid].estado == Pendente
      modifies this
      ensures Valid()
      ensures encomendas == old(encomendas)[eid := old(encomendas)[eid].(estado := Confirmada)]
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
      decreases eid
    {
      encomendas := encomendas[eid := encomendas[eid].(estado := Confirmada)];
    }

    method MarcarEncomendaEntregue(eid: EncomendaId)
      requires Valid()
      requires eid in encomendas && encomendas[eid].estado == Confirmada
      modifies this
      ensures Valid()
      ensures encomendas == old(encomendas)[eid := old(encomendas)[eid].(estado := Entregue)]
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
      decreases eid
    {
      encomendas := encomendas[eid := encomendas[eid].(estado := Entregue)];
    }

    method {:timeLimit 120} RegistarAvaliacao(avaliadorId: UtilizadorId, avaliadoId: UtilizadorId, eid: EncomendaId, nota: int, comentario: string)
        returns (ok: bool, erro: ErroAvaliacao, avaliacaoId: Option<AvaliacaoId>)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoAvaliacao(avaliadorId, avaliadoId, eid, nota)) != AvOk ==> !ok && erro == old(DiagnosticoAvaliacao(avaliadorId, avaliadoId, eid, nota)) && avaliacaoId == None && avaliacoes == old(avaliacoes) && utilizadores == old(utilizadores) && proximaAvaliacaoId == old(proximaAvaliacaoId)
      ensures old(DiagnosticoAvaliacao(avaliadorId, avaliadoId, eid, nota)) == AvOk ==> ok && erro == AvOk && avaliacaoId == Some(old(proximaAvaliacaoId)) && proximaAvaliacaoId == old(proximaAvaliacaoId) + 1 && avaliacoes == old(avaliacoes)[old(proximaAvaliacaoId) := Avaliacao(old(proximaAvaliacaoId), eid, avaliadorId, avaliadoId, nota, comentario)] && avaliadoId in old(utilizadores) && utilizadores == old(utilizadores)[avaliadoId := old(utilizadores)[avaliadoId].(somaEstrelas := old(utilizadores)[avaliadoId].somaEstrelas + nota, totalAvaliacoes := old(utilizadores)[avaliadoId].totalAvaliacoes + 1)]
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
      decreases avaliadorId, avaliadoId, eid, nota, comentario
    {
      var diag := DiagnosticoAvaliacao(avaliadorId, avaliadoId, eid, nota);
      if diag != AvOk {
        return false, diag, None;
      }
      var avid := proximaAvaliacaoId;
      var u := utilizadores[avaliadoId];
      utilizadores := utilizadores[avaliadoId := u.(somaEstrelas := u.somaEstrelas + nota, totalAvaliacoes := u.totalAvaliacoes + 1)];
      avaliacoes := avaliacoes[avid := Avaliacao(avid, eid, avaliadorId, avaliadoId, nota, comentario)];
      proximaAvaliacaoId := proximaAvaliacaoId + 1;
      return true, AvOk, Some(avid);
    }

    predicate JaExisteNegociacaoAberta(aid: AnuncioId, compradorId: UtilizadorId)
      reads this
      decreases {this}, aid, compradorId
    {
      exists nid: int {:trigger negociacoes[nid]} {:trigger nid in negociacoes} :: 
        nid in negociacoes &&
        negociacoes[nid].anuncioId == aid &&
        negociacoes[nid].compradorId == compradorId &&
        NegociacaoAberta(negociacoes[nid])
    }

    function DiagnosticoPropostaPreco(compradorId: UtilizadorId, aid: AnuncioId, preco: Centimos): ErroNegociacao
      reads this
      decreases {this}, compradorId, aid, preco
    {
      if compradorId !in sessoesAtivas then
        NgSessaoNaoIniciada
      else if compradorId !in utilizadores || utilizadores[compradorId].papel != Comprador then
        NgUtilizadorNaoComprador
      else if aid !in anuncios then
        NgAnuncioInexistente
      else if !AnuncioVisivelACompradores(anuncios[aid], relogioAtual) then
        NgAnuncioIndisponivel
      else if !PrecoValido(preco) then
        NgPrecoInvalido
      else if preco == anuncios[aid].precoCentimos then
        NgPrecoIgualAoAnuncio
      else if JaExisteNegociacaoAberta(aid, compradorId) then
        NgJaExisteNegociacaoAberta
      else
        NgOk
    }

    function DiagnosticoContraproposta(uid: UtilizadorId, nid: NegociacaoId, preco: Centimos): ErroNegociacao
      reads this
      decreases {this}, uid, nid, preco
    {
      if uid !in sessoesAtivas then
        NgSessaoNaoIniciada
      else if nid !in negociacoes then
        NgNegociacaoInexistente
      else if !NegociacaoAberta(negociacoes[nid]) then
        NgNegociacaoFechada
      else if uid != negociacoes[nid].compradorId && uid != negociacoes[nid].produtorId then
        NgNaoParticipante
      else if uid == negociacoes[nid].ultimoProponenteId then
        NgNaoEOTurno
      else if !PrecoValido(preco) then
        NgPrecoInvalido
      else if preco == negociacoes[nid].precoPropostoCentimos then
        NgPrecoIgualAoAtual
      else
        NgOk
    }

    function DiagnosticoAceitarProposta(uid: UtilizadorId, nid: NegociacaoId): ErroNegociacao
      reads this
      decreases {this}, uid, nid
    {
      if uid !in sessoesAtivas then
        NgSessaoNaoIniciada
      else if nid !in negociacoes then
        NgNegociacaoInexistente
      else if !NegociacaoAberta(negociacoes[nid]) then
        NgNegociacaoFechada
      else if uid != negociacoes[nid].compradorId && uid != negociacoes[nid].produtorId then
        NgNaoParticipante
      else if uid == negociacoes[nid].ultimoProponenteId then
        NgNaoEOTurno
      else
        NgOk
    }

    function DiagnosticoRejeitarProposta(produtorId: UtilizadorId, nid: NegociacaoId): ErroNegociacao
      reads this
      decreases {this}, produtorId, nid
    {
      if produtorId !in sessoesAtivas then
        NgSessaoNaoIniciada
      else if nid !in negociacoes then
        NgNegociacaoInexistente
      else if produtorId != negociacoes[nid].produtorId then
        NgUtilizadorNaoProdutor
      else if !NegociacaoAberta(negociacoes[nid]) then
        NgNegociacaoFechada
      else if negociacoes[nid].ultimoProponenteId != negociacoes[nid].compradorId then
        NgNaoEOTurno
      else
        NgOk
    }

    function DiagnosticoRetirarProposta(compradorId: UtilizadorId, nid: NegociacaoId): ErroNegociacao
      reads this
      decreases {this}, compradorId, nid
    {
      if compradorId !in sessoesAtivas then
        NgSessaoNaoIniciada
      else if nid !in negociacoes then
        NgNegociacaoInexistente
      else if compradorId != negociacoes[nid].compradorId then
        NgNaoParticipante
      else if !NegociacaoAberta(negociacoes[nid]) then
        NgNegociacaoFechada
      else if negociacoes[nid].ultimoProponenteId != negociacoes[nid].produtorId then
        NgNaoEOTurno
      else
        NgOk
    }

    function DiagnosticoEncomendaNegociada(compradorId: UtilizadorId, nid: NegociacaoId, qtdKg: int): ErroNegociacao
      reads this
      decreases {this}, compradorId, nid, qtdKg
    {
      if compradorId !in sessoesAtivas then
        NgSessaoNaoIniciada
      else if compradorId !in utilizadores || utilizadores[compradorId].papel != Comprador then
        NgUtilizadorNaoComprador
      else if nid !in negociacoes then
        NgNegociacaoInexistente
      else if negociacoes[nid].compradorId != compradorId then
        NgNaoParticipante
      else if negociacoes[nid].estado != Aceite then
        NgNegociacaoNaoAceite
      else if negociacoes[nid].anuncioId !in anuncios then
        NgAnuncioIndisponivel
      else if !AnuncioVisivelACompradores(anuncios[negociacoes[nid].anuncioId], relogioAtual) then
        NgAnuncioIndisponivel
      else if !QuantidadeValida(qtdKg) then
        NgQuantidadeInvalida
      else if qtdKg > anuncios[negociacoes[nid].anuncioId].qtdDisponivelKg then
        NgStockInsuficiente
      else
        NgOk
    }

    method ProporPreco(compradorId: UtilizadorId, aid: AnuncioId, preco: Centimos)
        returns (ok: bool, erro: ErroNegociacao, nidOpt: Option<NegociacaoId>)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoPropostaPreco(compradorId, aid, preco)) != NgOk ==> !ok && erro == old(DiagnosticoPropostaPreco(compradorId, aid, preco))
      ensures !ok ==> erro != NgOk && nidOpt == None && negociacoes == old(negociacoes) && proximaNegociacaoId == old(proximaNegociacaoId)
      ensures old(DiagnosticoPropostaPreco(compradorId, aid, preco)) == NgOk ==> ok && erro == NgOk && nidOpt == Some(old(proximaNegociacaoId))
      ensures ok ==> aid in old(anuncios) && erro == NgOk && nidOpt == Some(old(proximaNegociacaoId)) && proximaNegociacaoId == old(proximaNegociacaoId) + 1 && negociacoes == old(negociacoes)[old(proximaNegociacaoId) := Negociacao(old(proximaNegociacaoId), aid, compradorId, old(anuncios)[aid].produtorId, old(anuncios)[aid].precoCentimos, preco, compradorId, Aberta)]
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
      decreases compradorId, aid, preco
    {
      var diag := DiagnosticoPropostaPreco(compradorId, aid, preco);
      if diag != NgOk {
        return false, diag, None;
      }
      nidOpt := Some(proximaNegociacaoId);
      negociacoes := negociacoes[proximaNegociacaoId := Negociacao(proximaNegociacaoId, aid, compradorId, anuncios[aid].produtorId, anuncios[aid].precoCentimos, preco, compradorId, Aberta)];
      proximaNegociacaoId := proximaNegociacaoId + 1;
      return true, NgOk, nidOpt;
    }

    method EnviarContraproposta(uid: UtilizadorId, nid: NegociacaoId, preco: Centimos)
        returns (ok: bool, erro: ErroNegociacao)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoContraproposta(uid, nid, preco)) != NgOk ==> !ok && erro == old(DiagnosticoContraproposta(uid, nid, preco))
      ensures !ok ==> erro != NgOk && negociacoes == old(negociacoes)
      ensures old(DiagnosticoContraproposta(uid, nid, preco)) == NgOk ==> ok && erro == NgOk
      ensures ok ==> nid in old(negociacoes) && erro == NgOk && negociacoes == old(negociacoes)[nid := old(negociacoes)[nid].(precoPropostoCentimos := preco, ultimoProponenteId := uid, estado := Contraproposta)]
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
      decreases uid, nid, preco
    {
      var diag := DiagnosticoContraproposta(uid, nid, preco);
      if diag != NgOk {
        return false, diag;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(precoPropostoCentimos := preco, ultimoProponenteId := uid, estado := Contraproposta)];
      return true, NgOk;
    }

    method AceitarProposta(uid: UtilizadorId, nid: NegociacaoId)
        returns (ok: bool, erro: ErroNegociacao)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoAceitarProposta(uid, nid)) != NgOk ==> !ok && erro == old(DiagnosticoAceitarProposta(uid, nid))
      ensures !ok ==> erro != NgOk && negociacoes == old(negociacoes)
      ensures old(DiagnosticoAceitarProposta(uid, nid)) == NgOk ==> ok && erro == NgOk
      ensures ok ==> nid in old(negociacoes) && erro == NgOk && negociacoes == old(negociacoes)[nid := old(negociacoes)[nid].(estado := Aceite)]
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
      decreases uid, nid
    {
      var diag := DiagnosticoAceitarProposta(uid, nid);
      if diag != NgOk {
        return false, diag;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(estado := Aceite)];
      return true, NgOk;
    }

    method RejeitarProposta(produtorId: UtilizadorId, nid: NegociacaoId)
        returns (ok: bool, erro: ErroNegociacao)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoRejeitarProposta(produtorId, nid)) != NgOk ==> !ok && erro == old(DiagnosticoRejeitarProposta(produtorId, nid))
      ensures !ok ==> erro != NgOk && negociacoes == old(negociacoes)
      ensures old(DiagnosticoRejeitarProposta(produtorId, nid)) == NgOk ==> ok && erro == NgOk
      ensures ok ==> nid in old(negociacoes) && erro == NgOk && negociacoes == old(negociacoes)[nid := old(negociacoes)[nid].(estado := Rejeitada)]
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
      decreases produtorId, nid
    {
      var diag := DiagnosticoRejeitarProposta(produtorId, nid);
      if diag != NgOk {
        return false, diag;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(estado := Rejeitada)];
      return true, NgOk;
    }

    method RetirarProposta(compradorId: UtilizadorId, nid: NegociacaoId)
        returns (ok: bool, erro: ErroNegociacao)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoRetirarProposta(compradorId, nid)) != NgOk ==> !ok && erro == old(DiagnosticoRetirarProposta(compradorId, nid))
      ensures !ok ==> erro != NgOk && negociacoes == old(negociacoes)
      ensures old(DiagnosticoRetirarProposta(compradorId, nid)) == NgOk ==> ok && erro == NgOk
      ensures ok ==> nid in old(negociacoes) && erro == NgOk && negociacoes == old(negociacoes)[nid := old(negociacoes)[nid].(estado := Retirada)]
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures anuncios == old(anuncios)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures encomendas == old(encomendas)
      ensures avaliacoes == old(avaliacoes)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
      decreases compradorId, nid
    {
      var diag := DiagnosticoRetirarProposta(compradorId, nid);
      if diag != NgOk {
        return false, diag;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(estado := Retirada)];
      return true, NgOk;
    }

    method {:timeLimit 120} CriarEncomendaNegociada(compradorId: UtilizadorId, nid: NegociacaoId, qtdKg: int)
        returns (ok: bool, erro: ErroNegociacao, eidOpt: Option<EncomendaId>, precoAcordadoOpt: Option<Centimos>)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(DiagnosticoEncomendaNegociada(compradorId, nid, qtdKg)) != NgOk ==> !ok && erro == old(DiagnosticoEncomendaNegociada(compradorId, nid, qtdKg))
      ensures !ok ==> erro != NgOk && eidOpt == None && precoAcordadoOpt == None && encomendas == old(encomendas) && anuncios == old(anuncios) && negociacoes == old(negociacoes) && proximaEncomendaId == old(proximaEncomendaId)
      ensures ok ==> erro == NgOk && eidOpt == Some(old(proximaEncomendaId)) && proximaEncomendaId == old(proximaEncomendaId) + 1 && precoAcordadoOpt.Some?
      ensures ok && eidOpt.Some? ==> eidOpt.value in encomendas
      ensures ok && eidOpt.Some? && eidOpt.value in encomendas ==> encomendas[eidOpt.value].precoAcordadoCentimos == precoAcordadoOpt.value
      ensures ok && eidOpt.Some? && eidOpt.value in encomendas ==> encomendas[eidOpt.value].qtdReservadaKg == qtdKg
      ensures ok && nid in old(negociacoes) && old(negociacoes)[nid].anuncioId in old(anuncios) && old(negociacoes)[nid].anuncioId in anuncios ==> anuncios[old(negociacoes)[nid].anuncioId].qtdDisponivelKg == old(anuncios)[old(negociacoes)[nid].anuncioId].qtdDisponivelKg - qtdKg
      ensures ok ==> nid in negociacoes
      ensures ok && nid in negociacoes ==> negociacoes[nid].estado == Encomendada
      ensures old(DiagnosticoEncomendaNegociada(compradorId, nid, qtdKg)) == NgOk ==> ok && erro == NgOk
      ensures ok && nid in negociacoes ==> precoAcordadoOpt == Some(negociacoes[nid].precoPropostoCentimos)
      ensures relogioAtual == old(relogioAtual)
      ensures utilizadores == old(utilizadores)
      ensures sessoesAtivas == old(sessoesAtivas)
      ensures ordemAnuncios == old(ordemAnuncios)
      ensures rascunhos == old(rascunhos)
      ensures avaliacoes == old(avaliacoes)
      ensures proximoAnuncioId == old(proximoAnuncioId)
      ensures proximaAvaliacaoId == old(proximaAvaliacaoId)
      ensures proximaNegociacaoId == old(proximaNegociacaoId)
      decreases compradorId, nid, qtdKg
    {
      var diag := DiagnosticoEncomendaNegociada(compradorId, nid, qtdKg);
      if diag != NgOk {
        return false, diag, None, None;
      }
      var n := negociacoes[nid];
      negociacoes := negociacoes[nid := n.(estado := Encomendada)];
      assert Valid();
      var eid := CriarEncomendaPendente(compradorId, n.anuncioId, qtdKg, n.precoPropostoCentimos);
      return true, NgOk, Some(eid), Some(n.precoPropostoCentimos);
    }
  }
}
")]

//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

// When --include-runtime is true, this file is directly prepended
// to the output program. We have to avoid these using directives in that case
// since they can only appear before any other declarations.
// The DafnyRuntime.csproj file is the only place that ISDAFNYRUNTIMELIB is defined,
// so these are only active when building the C# DafnyRuntime.dll library.
#if ISDAFNYRUNTIMELIB
using System; // for Func
using System.Numerics;
using System.Collections;
#endif

namespace DafnyAssembly {
  [AttributeUsage(AttributeTargets.Assembly)]
  public class DafnySourceAttribute : Attribute {
    public readonly string dafnySourceText;
    public DafnySourceAttribute(string txt) { dafnySourceText = txt; }
  }
}

namespace Dafny {
  using System.Collections.Generic;
  using System.Collections.Immutable;
  using System.Linq;

  // Similar to System.Text.Rune, which would be perfect to use
  // except that it isn't available in the platforms we support
  // (.NET Standard 2.0 and .NET Framework 4.5.2)
  public readonly struct Rune : IComparable, IComparable<Rune>, IEquatable<Rune> {

    private readonly uint _value;

    public Rune(int value)
      : this((uint)value) {
    }

    public Rune(uint value) {
      if (!(value < 0xD800 || (0xE000 <= value && value < 0x11_0000))) {
        throw new ArgumentException();
      }

      _value = value;
    }

    public static bool IsRune(BigInteger i) {
      return (0 <= i && i < 0xD800) || (0xE000 <= i && i < 0x11_0000);
    }

    public int Value => (int)_value;

    public bool Equals(Rune other) => this == other;

    public override bool Equals(object obj) => (obj is Rune other) && Equals(other);

    public override int GetHashCode() => Value;

    // Values are always between 0 and 0x11_0000, so overflow isn't possible
    public int CompareTo(Rune other) => this.Value - other.Value;

    int IComparable.CompareTo(object obj) {
      switch (obj) {
        case null:
          return 1; // non-null ("this") always sorts after null
        case Rune other:
          return CompareTo(other);
        default:
          throw new ArgumentException();
      }
    }

    public static bool operator ==(Rune left, Rune right) => left._value == right._value;

    public static bool operator !=(Rune left, Rune right) => left._value != right._value;

    public static bool operator <(Rune left, Rune right) => left._value < right._value;

    public static bool operator <=(Rune left, Rune right) => left._value <= right._value;

    public static bool operator >(Rune left, Rune right) => left._value > right._value;

    public static bool operator >=(Rune left, Rune right) => left._value >= right._value;

    public static explicit operator Rune(int value) => new Rune(value);
    public static explicit operator Rune(BigInteger value) => new Rune((uint)value);

    // Defined this way to be consistent with System.Text.Rune,
    // but note that Dafny will use Helpers.ToString(rune),
    // which will print in the style of a character literal instead.
    public override string ToString() {
      return char.ConvertFromUtf32(Value);
    }

    // Replacement for String.EnumerateRunes() from newer platforms
    public static IEnumerable<Rune> Enumerate(string s) {
      var sLength = s.Length;
      for (var i = 0; i < sLength; i++) {
        if (char.IsHighSurrogate(s[i])) {
          if (char.IsLowSurrogate(s[i + 1])) {
            yield return (Rune)char.ConvertToUtf32(s[i], s[i + 1]);
            i++;
          } else {
            throw new ArgumentException();
          }
        } else if (char.IsLowSurrogate(s[i])) {
          throw new ArgumentException();
        } else {
          yield return (Rune)s[i];
        }
      }
    }
  }

  public interface ISet<out T> {
    int Count { get; }
    long LongCount { get; }
    IEnumerable<T> Elements { get; }
    IEnumerable<ISet<T>> AllSubsets { get; }
    bool Contains<G>(G t);
    bool EqualsAux(ISet<object> other);
    ISet<U> DowncastClone<U>(Func<T, U> converter);
  }

  public class Set<T> : ISet<T> {
    readonly ImmutableHashSet<T> setImpl;
    readonly bool containsNull;
    Set(ImmutableHashSet<T> d, bool containsNull) {
      this.setImpl = d;
      this.containsNull = containsNull;
    }

    public static readonly ISet<T> Empty = new Set<T>(ImmutableHashSet<T>.Empty, false);

    private static readonly TypeDescriptor<ISet<T>> _TYPE = new Dafny.TypeDescriptor<ISet<T>>(Empty);
    public static TypeDescriptor<ISet<T>> _TypeDescriptor() {
      return _TYPE;
    }

    public static ISet<T> FromElements(params T[] values) {
      return FromCollection(values);
    }

    public static Set<T> FromISet(ISet<T> s) {
      return s as Set<T> ?? FromCollection(s.Elements);
    }

    public static Set<T> FromCollection(IEnumerable<T> values) {
      var d = ImmutableHashSet<T>.Empty.ToBuilder();
      var containsNull = false;
      foreach (T t in values) {
        if (t == null) {
          containsNull = true;
        } else {
          d.Add(t);
        }
      }

      return new Set<T>(d.ToImmutable(), containsNull);
    }

    public static ISet<T> FromCollectionPlusOne(IEnumerable<T> values, T oneMoreValue) {
      var d = ImmutableHashSet<T>.Empty.ToBuilder();
      var containsNull = false;
      if (oneMoreValue == null) {
        containsNull = true;
      } else {
        d.Add(oneMoreValue);
      }

      foreach (T t in values) {
        if (t == null) {
          containsNull = true;
        } else {
          d.Add(t);
        }
      }

      return new Set<T>(d.ToImmutable(), containsNull);
    }

    public ISet<U> DowncastClone<U>(Func<T, U> converter) {
      if (this is ISet<U> th) {
        return th;
      } else {
        var d = ImmutableHashSet<U>.Empty.ToBuilder();
        foreach (var t in this.setImpl) {
          var u = converter(t);
          d.Add(u);
        }

        return new Set<U>(d.ToImmutable(), this.containsNull);
      }
    }

    public int Count {
      get { return this.setImpl.Count + (containsNull ? 1 : 0); }
    }

    public long LongCount {
      get { return this.setImpl.Count + (containsNull ? 1 : 0); }
    }

    public IEnumerable<T> Elements {
      get {
        if (containsNull) {
          yield return default(T);
        }

        foreach (var t in this.setImpl) {
          yield return t;
        }
      }
    }

    /// <summary>
    /// This is an inefficient iterator for producing all subsets of "this".
    /// </summary>
    public IEnumerable<ISet<T>> AllSubsets {
      get {
        // Start by putting all set elements into a list, but don't include null
        var elmts = new List<T>();
        elmts.AddRange(this.setImpl);
        var n = elmts.Count;
        var which = new bool[n];
        var s = ImmutableHashSet<T>.Empty.ToBuilder();
        while (true) {
          // yield both the subset without null and, if null is in the original set, the subset with null included
          var ihs = s.ToImmutable();
          yield return new Set<T>(ihs, false);
          if (containsNull) {
            yield return new Set<T>(ihs, true);
          }

          // "add 1" to "which", as if doing a carry chain.  For every digit changed, change the membership of the corresponding element in "s".
          int i = 0;
          for (; i < n && which[i]; i++) {
            which[i] = false;
            s.Remove(elmts[i]);
          }

          if (i == n) {
            // we have cycled through all the subsets
            break;
          }

          which[i] = true;
          s.Add(elmts[i]);
        }
      }
    }

    public bool Equals(ISet<T> other) {
      if (ReferenceEquals(this, other)) {
        return true;
      }

      if (other == null || Count != other.Count) {
        return false;
      }

      foreach (var elmt in Elements) {
        if (!other.Contains(elmt)) {
          return false;
        }
      }

      return true;
    }

    public override bool Equals(object other) {
      if (other is ISet<T>) {
        return Equals((ISet<T>)other);
      }

      var th = this as ISet<object>;
      var oth = other as ISet<object>;
      if (th != null && oth != null) {
        // We'd like to obtain the more specific type parameter U for oth's type ISet<U>.
        // We do that by making a dynamically dispatched call, like:
        //     oth.Equals(this)
        // The hope is then that its comparison "this is ISet<U>" (that is, the first "if" test
        // above, but in the call "oth.Equals(this)") will be true and the non-virtual Equals
        // can be called. However, such a recursive call to "oth.Equals(this)" could turn
        // into infinite recursion. Therefore, we instead call "oth.EqualsAux(this)", which
        // performs the desired type test, but doesn't recurse any further.
        return oth.EqualsAux(th);
      } else {
        return false;
      }
    }

    public bool EqualsAux(ISet<object> other) {
      var s = other as ISet<T>;
      if (s != null) {
        return Equals(s);
      } else {
        return false;
      }
    }

    public override int GetHashCode() {
      var hashCode = 1;
      if (containsNull) {
        hashCode = hashCode * (Dafny.Helpers.GetHashCode(default(T)) + 3);
      }

      foreach (var t in this.setImpl) {
        hashCode = hashCode * (Dafny.Helpers.GetHashCode(t) + 3);
      }

      return hashCode;
    }

    public override string ToString() {
      var s = "{";
      var sep = "";
      if (containsNull) {
        s += sep + Dafny.Helpers.ToString(default(T));
        sep = ", ";
      }

      foreach (var t in this.setImpl) {
        s += sep + Dafny.Helpers.ToString(t);
        sep = ", ";
      }

      return s + "}";
    }
    public static bool IsProperSubsetOf(ISet<T> th, ISet<T> other) {
      return th.Count < other.Count && IsSubsetOf(th, other);
    }
    public static bool IsSubsetOf(ISet<T> th, ISet<T> other) {
      if (other.Count < th.Count) {
        return false;
      }
      foreach (T t in th.Elements) {
        if (!other.Contains(t)) {
          return false;
        }
      }
      return true;
    }
    public static bool IsDisjointFrom(ISet<T> th, ISet<T> other) {
      ISet<T> a, b;
      if (th.Count < other.Count) {
        a = th; b = other;
      } else {
        a = other; b = th;
      }
      foreach (T t in a.Elements) {
        if (b.Contains(t)) {
          return false;
        }
      }
      return true;
    }
    public bool Contains<G>(G t) {
      return t == null ? containsNull : t is T && this.setImpl.Contains((T)(object)t);
    }
    public static ISet<T> Union(ISet<T> th, ISet<T> other) {
      var a = FromISet(th);
      var b = FromISet(other);
      return new Set<T>(a.setImpl.Union(b.setImpl), a.containsNull || b.containsNull);
    }
    public static ISet<T> Intersect(ISet<T> th, ISet<T> other) {
      var a = FromISet(th);
      var b = FromISet(other);
      return new Set<T>(a.setImpl.Intersect(b.setImpl), a.containsNull && b.containsNull);
    }
    public static ISet<T> Difference(ISet<T> th, ISet<T> other) {
      var a = FromISet(th);
      var b = FromISet(other);
      return new Set<T>(a.setImpl.Except(b.setImpl), a.containsNull && !b.containsNull);
    }
  }

  public interface IMultiSet<out T> {
    bool IsEmpty { get; }
    int Count { get; }
    long LongCount { get; }
    BigInteger ElementCount { get; }
    IEnumerable<T> Elements { get; }
    IEnumerable<T> UniqueElements { get; }
    bool Contains<G>(G t);
    BigInteger Select<G>(G t);
    IMultiSet<T> Update<G>(G t, BigInteger i);
    bool EqualsAux(IMultiSet<object> other);
    IMultiSet<U> DowncastClone<U>(Func<T, U> converter);
  }

  public class MultiSet<T> : IMultiSet<T> {
    readonly ImmutableDictionary<T, BigInteger> dict;
    readonly BigInteger occurrencesOfNull;  // stupidly, a Dictionary in .NET cannot use "null" as a key
    MultiSet(ImmutableDictionary<T, BigInteger>.Builder d, BigInteger occurrencesOfNull) {
      dict = d.ToImmutable();
      this.occurrencesOfNull = occurrencesOfNull;
    }
    public static readonly MultiSet<T> Empty = new MultiSet<T>(ImmutableDictionary<T, BigInteger>.Empty.ToBuilder(), BigInteger.Zero);

    private static readonly TypeDescriptor<IMultiSet<T>> _TYPE = new Dafny.TypeDescriptor<IMultiSet<T>>(Empty);
    public static TypeDescriptor<IMultiSet<T>> _TypeDescriptor() {
      return _TYPE;
    }

    public static MultiSet<T> FromIMultiSet(IMultiSet<T> s) {
      return s as MultiSet<T> ?? FromCollection(s.Elements);
    }
    public static MultiSet<T> FromElements(params T[] values) {
      var d = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      var occurrencesOfNull = BigInteger.Zero;
      foreach (T t in values) {
        if (t == null) {
          occurrencesOfNull++;
        } else {
          if (!d.TryGetValue(t, out var i)) {
            i = BigInteger.Zero;
          }
          d[t] = i + 1;
        }
      }
      return new MultiSet<T>(d, occurrencesOfNull);
    }

    public static MultiSet<T> FromCollection(IEnumerable<T> values) {
      var d = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      var occurrencesOfNull = BigInteger.Zero;
      foreach (T t in values) {
        if (t == null) {
          occurrencesOfNull++;
        } else {
          if (!d.TryGetValue(t,
                out var i)) {
            i = BigInteger.Zero;
          }

          d[t] = i + 1;
        }
      }

      return new MultiSet<T>(d,
        occurrencesOfNull);
    }

    public static MultiSet<T> FromSeq(ISequence<T> values) {
      var d = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      var occurrencesOfNull = BigInteger.Zero;
      foreach (var t in values) {
        if (t == null) {
          occurrencesOfNull++;
        } else {
          if (!d.TryGetValue(t,
                out var i)) {
            i = BigInteger.Zero;
          }

          d[t] = i + 1;
        }
      }

      return new MultiSet<T>(d,
        occurrencesOfNull);
    }
    public static MultiSet<T> FromSet(ISet<T> values) {
      var d = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      var containsNull = false;
      foreach (T t in values.Elements) {
        if (t == null) {
          containsNull = true;
        } else {
          d[t] = BigInteger.One;
        }
      }
      return new MultiSet<T>(d, containsNull ? BigInteger.One : BigInteger.Zero);
    }
    public IMultiSet<U> DowncastClone<U>(Func<T, U> converter) {
      if (this is IMultiSet<U> th) {
        return th;
      } else {
        var d = ImmutableDictionary<U, BigInteger>.Empty.ToBuilder();
        foreach (var item in this.dict) {
          var k = converter(item.Key);
          d.Add(k, item.Value);
        }
        return new MultiSet<U>(d, this.occurrencesOfNull);
      }
    }

    public bool Equals(IMultiSet<T> other) {
      return IsSubsetOf(this, other) && IsSubsetOf(other, this);
    }
    public override bool Equals(object other) {
      if (other is IMultiSet<T>) {
        return Equals((IMultiSet<T>)other);
      }
      var th = this as IMultiSet<object>;
      var oth = other as IMultiSet<object>;
      if (th != null && oth != null) {
        // See comment in Set.Equals
        return oth.EqualsAux(th);
      } else {
        return false;
      }
    }

    public bool EqualsAux(IMultiSet<object> other) {
      var s = other as IMultiSet<T>;
      if (s != null) {
        return Equals(s);
      } else {
        return false;
      }
    }

    public override int GetHashCode() {
      var hashCode = 1;
      if (occurrencesOfNull > 0) {
        var key = Dafny.Helpers.GetHashCode(default(T));
        key = (key << 3) | (key >> 29) ^ occurrencesOfNull.GetHashCode();
        hashCode = hashCode * (key + 3);
      }
      foreach (var kv in dict) {
        var key = Dafny.Helpers.GetHashCode(kv.Key);
        key = (key << 3) | (key >> 29) ^ kv.Value.GetHashCode();
        hashCode = hashCode * (key + 3);
      }
      return hashCode;
    }
    public override string ToString() {
      var s = "multiset{";
      var sep = "";
      for (var i = BigInteger.Zero; i < occurrencesOfNull; i++) {
        s += sep + Dafny.Helpers.ToString(default(T));
        sep = ", ";
      }
      foreach (var kv in dict) {
        var t = Dafny.Helpers.ToString(kv.Key);
        for (var i = BigInteger.Zero; i < kv.Value; i++) {
          s += sep + t;
          sep = ", ";
        }
      }
      return s + "}";
    }
    public static bool IsProperSubsetOf(IMultiSet<T> th, IMultiSet<T> other) {
      // Be sure to use ElementCount to avoid casting into 32 bits
      // integers that could lead to overflows (see https://github.com/dafny-lang/dafny/issues/5554)
      return th.ElementCount < other.ElementCount && IsSubsetOf(th, other);
    }
    public static bool IsSubsetOf(IMultiSet<T> th, IMultiSet<T> other) {
      var a = FromIMultiSet(th);
      var b = FromIMultiSet(other);
      if (b.occurrencesOfNull < a.occurrencesOfNull) {
        return false;
      }
      foreach (T t in a.dict.Keys) {
        if (b.dict.ContainsKey(t)) {
          if (b.dict[t] < a.dict[t]) {
            return false;
          }
        } else {
          if (a.dict[t] != BigInteger.Zero) {
            return false;
          }
        }
      }
      return true;
    }
    public static bool IsDisjointFrom(IMultiSet<T> th, IMultiSet<T> other) {
      foreach (T t in th.UniqueElements) {
        if (other.Contains(t)) {
          return false;
        }
      }
      return true;
    }

    public bool Contains<G>(G t) {
      return Select(t) != 0;
    }
    public BigInteger Select<G>(G t) {
      if (t == null) {
        return occurrencesOfNull;
      }

      if (t is T && dict.TryGetValue((T)(object)t, out var m)) {
        return m;
      } else {
        return BigInteger.Zero;
      }
    }
    public IMultiSet<T> Update<G>(G t, BigInteger i) {
      if (Select(t) == i) {
        return this;
      } else if (t == null) {
        var r = dict.ToBuilder();
        return new MultiSet<T>(r, i);
      } else {
        var r = dict.ToBuilder();
        r[(T)(object)t] = i;
        return new MultiSet<T>(r, occurrencesOfNull);
      }
    }
    public static IMultiSet<T> Union(IMultiSet<T> th, IMultiSet<T> other) {
      if (th.IsEmpty) {
        return other;
      } else if (other.IsEmpty) {
        return th;
      }
      var a = FromIMultiSet(th);
      var b = FromIMultiSet(other);
      var r = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      foreach (T t in a.dict.Keys) {
        if (!r.TryGetValue(t, out var i)) {
          i = BigInteger.Zero;
        }
        r[t] = i + a.dict[t];
      }
      foreach (T t in b.dict.Keys) {
        if (!r.TryGetValue(t, out var i)) {
          i = BigInteger.Zero;
        }
        r[t] = i + b.dict[t];
      }
      return new MultiSet<T>(r, a.occurrencesOfNull + b.occurrencesOfNull);
    }
    public static IMultiSet<T> Intersect(IMultiSet<T> th, IMultiSet<T> other) {
      if (th.IsEmpty) {
        return th;
      } else if (other.IsEmpty) {
        return other;
      }
      var a = FromIMultiSet(th);
      var b = FromIMultiSet(other);
      var r = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      foreach (T t in a.dict.Keys) {
        if (b.dict.ContainsKey(t)) {
          r.Add(t, a.dict[t] < b.dict[t] ? a.dict[t] : b.dict[t]);
        }
      }
      return new MultiSet<T>(r, a.occurrencesOfNull < b.occurrencesOfNull ? a.occurrencesOfNull : b.occurrencesOfNull);
    }
    public static IMultiSet<T> Difference(IMultiSet<T> th, IMultiSet<T> other) { // \result == this - other
      if (other.IsEmpty) {
        return th;
      }
      var a = FromIMultiSet(th);
      var b = FromIMultiSet(other);
      var r = ImmutableDictionary<T, BigInteger>.Empty.ToBuilder();
      foreach (T t in a.dict.Keys) {
        if (!b.dict.ContainsKey(t)) {
          r.Add(t, a.dict[t]);
        } else if (b.dict[t] < a.dict[t]) {
          r.Add(t, a.dict[t] - b.dict[t]);
        }
      }
      return new MultiSet<T>(r, b.occurrencesOfNull < a.occurrencesOfNull ? a.occurrencesOfNull - b.occurrencesOfNull : BigInteger.Zero);
    }

    public bool IsEmpty { get { return occurrencesOfNull == 0 && dict.IsEmpty; } }

    public int Count {
      get { return (int)ElementCount; }
    }
    public long LongCount {
      get { return (long)ElementCount; }
    }

    public BigInteger ElementCount {
      get {
        // This is inefficient
        var c = occurrencesOfNull;
        foreach (var item in dict) {
          c += item.Value;
        }
        return c;
      }
    }

    public IEnumerable<T> Elements {
      get {
        for (var i = BigInteger.Zero; i < occurrencesOfNull; i++) {
          yield return default(T);
        }
        foreach (var item in dict) {
          for (var i = BigInteger.Zero; i < item.Value; i++) {
            yield return item.Key;
          }
        }
      }
    }

    public IEnumerable<T> UniqueElements {
      get {
        if (!occurrencesOfNull.IsZero) {
          yield return default(T);
        }
        foreach (var key in dict.Keys) {
          if (dict[key] != 0) {
            yield return key;
          }
        }
      }
    }
  }

  public interface IMap<out U, out V> {
    int Count { get; }
    long LongCount { get; }
    ISet<U> Keys { get; }
    ISet<V> Values { get; }
    IEnumerable<IPair<U, V>> ItemEnumerable { get; }
    bool Contains<G>(G t);
    /// <summary>
    /// Returns "true" iff "this is IMap<object, object>" and "this" equals "other".
    /// </summary>
    bool EqualsObjObj(IMap<object, object> other);
    IMap<UU, VV> DowncastClone<UU, VV>(Func<U, UU> keyConverter, Func<V, VV> valueConverter);
  }

  public class Map<U, V> : IMap<U, V> {
    readonly ImmutableDictionary<U, V> dict;
    readonly bool hasNullKey;  // true when "null" is a key of the Map
    readonly V nullValue;  // if "hasNullKey", the value that "null" maps to

    private Map(ImmutableDictionary<U, V>.Builder d, bool hasNullKey, V nullValue) {
      dict = d.ToImmutable();
      this.hasNullKey = hasNullKey;
      this.nullValue = nullValue;
    }
    public static readonly Map<U, V> Empty = new Map<U, V>(ImmutableDictionary<U, V>.Empty.ToBuilder(), false, default(V));

    private Map(ImmutableDictionary<U, V> d, bool hasNullKey, V nullValue) {
      dict = d;
      this.hasNullKey = hasNullKey;
      this.nullValue = nullValue;
    }

    private static readonly TypeDescriptor<IMap<U, V>> _TYPE = new Dafny.TypeDescriptor<IMap<U, V>>(Empty);
    public static TypeDescriptor<IMap<U, V>> _TypeDescriptor() {
      return _TYPE;
    }

    public static Map<U, V> FromElements(params IPair<U, V>[] values) {
      var d = ImmutableDictionary<U, V>.Empty.ToBuilder();
      var hasNullKey = false;
      var nullValue = default(V);
      foreach (var p in values) {
        if (p.Car == null) {
          hasNullKey = true;
          nullValue = p.Cdr;
        } else {
          d[p.Car] = p.Cdr;
        }
      }
      return new Map<U, V>(d, hasNullKey, nullValue);
    }
    public static Map<U, V> FromCollection(IEnumerable<IPair<U, V>> values) {
      var d = ImmutableDictionary<U, V>.Empty.ToBuilder();
      var hasNullKey = false;
      var nullValue = default(V);
      foreach (var p in values) {
        if (p.Car == null) {
          hasNullKey = true;
          nullValue = p.Cdr;
        } else {
          d[p.Car] = p.Cdr;
        }
      }
      return new Map<U, V>(d, hasNullKey, nullValue);
    }
    public static Map<U, V> FromIMap(IMap<U, V> m) {
      return m as Map<U, V> ?? FromCollection(m.ItemEnumerable);
    }
    public IMap<UU, VV> DowncastClone<UU, VV>(Func<U, UU> keyConverter, Func<V, VV> valueConverter) {
      if (this is IMap<UU, VV> th) {
        return th;
      } else {
        var d = ImmutableDictionary<UU, VV>.Empty.ToBuilder();
        foreach (var item in this.dict) {
          var k = keyConverter(item.Key);
          var v = valueConverter(item.Value);
          d.Add(k, v);
        }
        return new Map<UU, VV>(d, this.hasNullKey, (VV)(object)this.nullValue);
      }
    }
    public int Count {
      get { return dict.Count + (hasNullKey ? 1 : 0); }
    }
    public long LongCount {
      get { return dict.Count + (hasNullKey ? 1 : 0); }
    }

    public bool Equals(IMap<U, V> other) {
      if (ReferenceEquals(this, other)) {
        return true;
      }

      if (other == null || LongCount != other.LongCount) {
        return false;
      }

      if (hasNullKey) {
        if (!other.Contains(default(U)) || !object.Equals(nullValue, Select(other, default(U)))) {
          return false;
        }
      }

      foreach (var item in dict) {
        if (!other.Contains(item.Key) || !object.Equals(item.Value, Select(other, item.Key))) {
          return false;
        }
      }
      return true;
    }
    public bool EqualsObjObj(IMap<object, object> other) {
      if (ReferenceEquals(this, other)) {
        return true;
      }
      if (!(this is IMap<object, object>) || other == null || LongCount != other.LongCount) {
        return false;
      }
      var oth = Map<object, object>.FromIMap(other);
      if (hasNullKey) {
        if (!oth.Contains(default(U)) || !object.Equals(nullValue, Map<object, object>.Select(oth, default(U)))) {
          return false;
        }
      }
      foreach (var item in dict) {
        if (!other.Contains(item.Key) || !object.Equals(item.Value, Map<object, object>.Select(oth, item.Key))) {
          return false;
        }
      }
      return true;
    }
    public override bool Equals(object other) {
      // See comment in Set.Equals
      var m = other as IMap<U, V>;
      if (m != null) {
        return Equals(m);
      }
      var imapoo = other as IMap<object, object>;
      if (imapoo != null) {
        return EqualsObjObj(imapoo);
      } else {
        return false;
      }
    }

    public override int GetHashCode() {
      var hashCode = 1;
      if (hasNullKey) {
        var key = Dafny.Helpers.GetHashCode(default(U));
        key = (key << 3) | (key >> 29) ^ Dafny.Helpers.GetHashCode(nullValue);
        hashCode = hashCode * (key + 3);
      }
      foreach (var kv in dict) {
        var key = Dafny.Helpers.GetHashCode(kv.Key);
        key = (key << 3) | (key >> 29) ^ Dafny.Helpers.GetHashCode(kv.Value);
        hashCode = hashCode * (key + 3);
      }
      return hashCode;
    }
    public override string ToString() {
      var s = "map[";
      var sep = "";
      if (hasNullKey) {
        s += sep + Dafny.Helpers.ToString(default(U)) + " := " + Dafny.Helpers.ToString(nullValue);
        sep = ", ";
      }
      foreach (var kv in dict) {
        s += sep + Dafny.Helpers.ToString(kv.Key) + " := " + Dafny.Helpers.ToString(kv.Value);
        sep = ", ";
      }
      return s + "]";
    }
    public bool Contains<G>(G u) {
      return u == null ? hasNullKey : u is U && dict.ContainsKey((U)(object)u);
    }
    public static V Select(IMap<U, V> th, U index) {
      // the following will throw an exception if "index" in not a key of the map
      var m = FromIMap(th);
      return index == null && m.hasNullKey ? m.nullValue : m.dict[index];
    }
    public static IMap<U, V> Update(IMap<U, V> th, U index, V val) {
      var m = FromIMap(th);
      var d = m.dict.ToBuilder();
      if (index == null) {
        return new Map<U, V>(d, true, val);
      } else {
        d[index] = val;
        return new Map<U, V>(d, m.hasNullKey, m.nullValue);
      }
    }

    public static IMap<U, V> Merge(IMap<U, V> th, IMap<U, V> other) {
      var a = FromIMap(th);
      var b = FromIMap(other);
      ImmutableDictionary<U, V> d = a.dict.SetItems(b.dict);
      return new Map<U, V>(d, a.hasNullKey || b.hasNullKey, b.hasNullKey ? b.nullValue : a.nullValue);
    }

    public static IMap<U, V> Subtract(IMap<U, V> th, ISet<U> keys) {
      var a = FromIMap(th);
      ImmutableDictionary<U, V> d = a.dict.RemoveRange(keys.Elements);
      return new Map<U, V>(d, a.hasNullKey && !keys.Contains<object>(null), a.nullValue);
    }

    public ISet<U> Keys {
      get {
        if (hasNullKey) {
          return Dafny.Set<U>.FromCollectionPlusOne(dict.Keys, default(U));
        } else {
          return Dafny.Set<U>.FromCollection(dict.Keys);
        }
      }
    }
    public ISet<V> Values {
      get {
        if (hasNullKey) {
          return Dafny.Set<V>.FromCollectionPlusOne(dict.Values, nullValue);
        } else {
          return Dafny.Set<V>.FromCollection(dict.Values);
        }
      }
    }

    public IEnumerable<IPair<U, V>> ItemEnumerable {
      get {
        if (hasNullKey) {
          yield return new Pair<U, V>(default(U), nullValue);
        }
        foreach (KeyValuePair<U, V> kvp in dict) {
          yield return new Pair<U, V>(kvp.Key, kvp.Value);
        }
      }
    }

    public static ISet<_System._ITuple2<U, V>> Items(IMap<U, V> m) {
      var result = new HashSet<_System._ITuple2<U, V>>();
      foreach (var item in m.ItemEnumerable) {
        result.Add(_System.Tuple2<U, V>.create(item.Car, item.Cdr));
      }
      return Dafny.Set<_System._ITuple2<U, V>>.FromCollection(result);
    }
  }

  public interface ISequence<out T> : IEnumerable<T> {
    long LongCount { get; }
    int Count { get; }
    [Obsolete("Use CloneAsArray() instead of Elements (both perform a copy).")]
    T[] Elements { get; }
    T[] CloneAsArray();
    IEnumerable<T> UniqueElements { get; }
    T Select(ulong index);
    T Select(long index);
    T Select(uint index);
    T Select(int index);
    T Select(BigInteger index);
    bool Contains<G>(G g);
    ISequence<T> Take(long m);
    ISequence<T> Take(ulong n);
    ISequence<T> Take(BigInteger n);
    ISequence<T> Drop(long m);
    ISequence<T> Drop(ulong n);
    ISequence<T> Drop(BigInteger n);
    ISequence<T> Subsequence(long lo, long hi);
    ISequence<T> Subsequence(long lo, ulong hi);
    ISequence<T> Subsequence(long lo, BigInteger hi);
    ISequence<T> Subsequence(ulong lo, long hi);
    ISequence<T> Subsequence(ulong lo, ulong hi);
    ISequence<T> Subsequence(ulong lo, BigInteger hi);
    ISequence<T> Subsequence(BigInteger lo, long hi);
    ISequence<T> Subsequence(BigInteger lo, ulong hi);
    ISequence<T> Subsequence(BigInteger lo, BigInteger hi);
    bool EqualsAux(ISequence<object> other);
    ISequence<U> DowncastClone<U>(Func<T, U> converter);
    string ToVerbatimString(bool asLiteral);
  }

  public abstract class Sequence<T> : ISequence<T> {
    public static readonly ISequence<T> Empty = new ArraySequence<T>(new T[0]);

    private static readonly TypeDescriptor<ISequence<T>> _TYPE = new Dafny.TypeDescriptor<ISequence<T>>(Empty);
    public static TypeDescriptor<ISequence<T>> _TypeDescriptor() {
      return _TYPE;
    }

    public static ISequence<T> Create(BigInteger length, System.Func<BigInteger, T> init) {
      var len = (int)length;
      var builder = ImmutableArray.CreateBuilder<T>(len);
      for (int i = 0; i < len; i++) {
        builder.Add(init(new BigInteger(i)));
      }
      return new ArraySequence<T>(builder.MoveToImmutable());
    }
    public static ISequence<T> FromArray(T[] values) {
      return new ArraySequence<T>(values);
    }
    public static ISequence<T> FromElements(params T[] values) {
      return new ArraySequence<T>(values);
    }
    public static ISequence<char> FromString(string s) {
      return new ArraySequence<char>(s.ToCharArray());
    }
    public static ISequence<Rune> UnicodeFromString(string s) {
      var runes = new List<Rune>();

      foreach (var rune in Rune.Enumerate(s)) {
        runes.Add(rune);
      }
      return new ArraySequence<Rune>(runes.ToArray());
    }

    public static ISequence<ISequence<char>> FromMainArguments(string[] args) {
      Dafny.ISequence<char>[] dafnyArgs = new Dafny.ISequence<char>[args.Length + 1];
      dafnyArgs[0] = Dafny.Sequence<char>.FromString("dotnet");
      for (var i = 0; i < args.Length; i++) {
        dafnyArgs[i + 1] = Dafny.Sequence<char>.FromString(args[i]);
      }

      return Sequence<ISequence<char>>.FromArray(dafnyArgs);
    }
    public static ISequence<ISequence<Rune>> UnicodeFromMainArguments(string[] args) {
      Dafny.ISequence<Rune>[] dafnyArgs = new Dafny.ISequence<Rune>[args.Length + 1];
      dafnyArgs[0] = Dafny.Sequence<Rune>.UnicodeFromString("dotnet");
      for (var i = 0; i < args.Length; i++) {
        dafnyArgs[i + 1] = Dafny.Sequence<Rune>.UnicodeFromString(args[i]);
      }

      return Sequence<ISequence<Rune>>.FromArray(dafnyArgs);
    }

    public ISequence<U> DowncastClone<U>(Func<T, U> converter) {
      if (this is ISequence<U> th) {
        return th;
      } else {
        var values = new U[this.LongCount];
        for (long i = 0; i < this.LongCount; i++) {
          var val = converter(this.Select(i));
          values[i] = val;
        }
        return new ArraySequence<U>(values);
      }
    }
    public static ISequence<T> Update(ISequence<T> sequence, long index, T t) {
      T[] tmp = sequence.CloneAsArray();
      tmp[index] = t;
      return new ArraySequence<T>(tmp);
    }
    public static ISequence<T> Update(ISequence<T> sequence, ulong index, T t) {
      return Update(sequence, (long)index, t);
    }
    public static ISequence<T> Update(ISequence<T> sequence, BigInteger index, T t) {
      return Update(sequence, (long)index, t);
    }
    public static bool EqualUntil(ISequence<T> left, ISequence<T> right, int n) {
      for (int i = 0; i < n; i++) {
        if (!Equals(left.Select(i), right.Select(i))) {
          return false;
        }
      }
      return true;
    }
    public static bool IsPrefixOf(ISequence<T> left, ISequence<T> right) {
      int n = left.Count;
      return n <= right.Count && EqualUntil(left, right, n);
    }
    public static bool IsProperPrefixOf(ISequence<T> left, ISequence<T> right) {
      int n = left.Count;
      return n < right.Count && EqualUntil(left, right, n);
    }
    public static ISequence<T> Concat(ISequence<T> left, ISequence<T> right) {
      if (left.Count == 0) {
        return right;
      }
      if (right.Count == 0) {
        return left;
      }
      return new ConcatSequence<T>(left, right);
    }
    // Make Count a public abstract instead of LongCount, since the "array size is limited to a total of 4 billion
    // elements, and to a maximum index of 0X7FEFFFFF". Therefore, as a protection, limit this to int32.
    // https://docs.microsoft.com/en-us/dotnet/api/system.array
    public abstract int Count { get; }
    public long LongCount {
      get { return Count; }
    }
    // ImmutableElements cannot be public in the interface since ImmutableArray<T> leads to a
    // "covariant type T occurs in invariant position" error. There do not appear to be interfaces for ImmutableArray<T>
    // that resolve this.
    internal abstract ImmutableArray<T> ImmutableElements { get; }

    public T[] Elements { get { return CloneAsArray(); } }

    public T[] CloneAsArray() {
      return ImmutableElements.ToArray();
    }

    public IEnumerable<T> UniqueElements {
      get {
        return Set<T>.FromCollection(ImmutableElements).Elements;
      }
    }

    public IEnumerator<T> GetEnumerator() {
      foreach (var el in ImmutableElements) {
        yield return el;
      }
    }

    IEnumerator IEnumerable.GetEnumerator() {
      return GetEnumerator();
    }

    public T Select(ulong index) {
      return ImmutableElements[checked((int)index)];
    }
    public T Select(long index) {
      return ImmutableElements[checked((int)index)];
    }
    public T Select(uint index) {
      return ImmutableElements[checked((int)index)];
    }
    public T Select(int index) {
      return ImmutableElements[index];
    }
    public T Select(BigInteger index) {
      return ImmutableElements[(int)index];
    }
    public bool Equals(ISequence<T> other) {
      return ReferenceEquals(this, other) || (Count == other.Count && EqualUntil(this, other, Count));
    }
    public override bool Equals(object other) {
      if (other is ISequence<T>) {
        return Equals((ISequence<T>)other);
      }
      var th = this as ISequence<object>;
      var oth = other as ISequence<object>;
      if (th != null && oth != null) {
        // see explanation in Set.Equals
        return oth.EqualsAux(th);
      } else {
        return false;
      }
    }
    public bool EqualsAux(ISequence<object> other) {
      var s = other as ISequence<T>;
      if (s != null) {
        return Equals(s);
      } else {
        return false;
      }
    }
    public override int GetHashCode() {
      ImmutableArray<T> elmts = ImmutableElements;
      // https://devblogs.microsoft.com/dotnet/please-welcome-immutablearrayt/
      if (elmts.IsDefaultOrEmpty) {
        return 0;
      }

      var hashCode = 0;
      for (var i = 0; i < elmts.Length; i++) {
        hashCode = (hashCode << 3) | (hashCode >> 29) ^ Dafny.Helpers.GetHashCode(elmts[i]);
      }
      return hashCode;
    }
    public override string ToString() {
      if (typeof(T) == typeof(char)) {
        return string.Concat(this);
      } else {
        return "[" + string.Join(", ", ImmutableElements.Select(Dafny.Helpers.ToString)) + "]";
      }
    }

    public string ToVerbatimString(bool asLiteral) {
      var builder = new System.Text.StringBuilder();
      if (asLiteral) {
        builder.Append('"');
      }
      foreach (var c in this) {
        var rune = (Rune)(object)c;
        if (asLiteral) {
          builder.Append(Helpers.EscapeCharacter(rune));
        } else {
          builder.Append(char.ConvertFromUtf32(rune.Value));
        }
      }
      if (asLiteral) {
        builder.Append('"');
      }
      return builder.ToString();
    }

    public bool Contains<G>(G g) {
      if (g == null || g is T) {
        var t = (T)(object)g;
        return ImmutableElements.Contains(t);
      }
      return false;
    }
    public ISequence<T> Take(long m) {
      return Subsequence(0, m);
    }
    public ISequence<T> Take(ulong n) {
      return Take((long)n);
    }
    public ISequence<T> Take(BigInteger n) {
      return Take((long)n);
    }
    public ISequence<T> Drop(long m) {
      return Subsequence(m, Count);
    }
    public ISequence<T> Drop(ulong n) {
      return Drop((long)n);
    }
    public ISequence<T> Drop(BigInteger n) {
      return Drop((long)n);
    }
    public ISequence<T> Subsequence(long lo, long hi) {
      if (lo == 0 && hi == Count) {
        return this;
      }
      int startingIndex = checked((int)lo);
      var length = checked((int)hi) - startingIndex;
      return new ArraySequence<T>(ImmutableArray.Create<T>(ImmutableElements, startingIndex, length));
    }
    public ISequence<T> Subsequence(long lo, ulong hi) {
      return Subsequence(lo, (long)hi);
    }
    public ISequence<T> Subsequence(long lo, BigInteger hi) {
      return Subsequence(lo, (long)hi);
    }
    public ISequence<T> Subsequence(ulong lo, long hi) {
      return Subsequence((long)lo, hi);
    }
    public ISequence<T> Subsequence(ulong lo, ulong hi) {
      return Subsequence((long)lo, (long)hi);
    }
    public ISequence<T> Subsequence(ulong lo, BigInteger hi) {
      return Subsequence((long)lo, (long)hi);
    }
    public ISequence<T> Subsequence(BigInteger lo, long hi) {
      return Subsequence((long)lo, hi);
    }
    public ISequence<T> Subsequence(BigInteger lo, ulong hi) {
      return Subsequence((long)lo, (long)hi);
    }
    public ISequence<T> Subsequence(BigInteger lo, BigInteger hi) {
      return Subsequence((long)lo, (long)hi);
    }
  }

  internal class ArraySequence<T> : Sequence<T> {
    private readonly ImmutableArray<T> elmts;

    internal ArraySequence(ImmutableArray<T> ee) {
      elmts = ee;
    }
    internal ArraySequence(T[] ee) {
      elmts = ImmutableArray.Create<T>(ee);
    }

    internal override ImmutableArray<T> ImmutableElements {
      get {
        return elmts;
      }
    }

    public override int Count {
      get {
        return elmts.Length;
      }
    }
  }

  internal class ConcatSequence<T> : Sequence<T> {
    // INVARIANT: Either left != null, right != null, and elmts's underlying array == null or
    // left == null, right == null, and elmts's underlying array != null
    internal volatile ISequence<T> left, right;
    internal ImmutableArray<T> elmts;
    private readonly int count;

    internal ConcatSequence(ISequence<T> left, ISequence<T> right) {
      this.left = left;
      this.right = right;
      this.count = left.Count + right.Count;
    }

    internal override ImmutableArray<T> ImmutableElements {
      get {
        // IsDefault returns true if the underlying array is a null reference
        // https://devblogs.microsoft.com/dotnet/please-welcome-immutablearrayt/
        if (elmts.IsDefault) {
          elmts = ComputeElements();
          // We don't need the original sequences anymore; let them be
          // garbage-collected
          left = null;
          right = null;
        }
        return elmts;
      }
    }

    public override int Count {
      get {
        return count;
      }
    }

    internal ImmutableArray<T> ComputeElements() {
      // Traverse the tree formed by all descendants which are ConcatSequences
      var ansBuilder = ImmutableArray.CreateBuilder<T>(count);
      var toVisit = new Stack<ISequence<T>>();
      var leftBuffer = left;
      var rightBuffer = right;
      if (left == null || right == null) {
        // elmts can't be .IsDefault while either left, or right are null
        return elmts;
      }
      toVisit.Push(rightBuffer);
      toVisit.Push(leftBuffer);

      while (toVisit.Count != 0) {
        var seq = toVisit.Pop();
        if (seq is ConcatSequence<T> cs && cs.elmts.IsDefault) {
          leftBuffer = cs.left;
          rightBuffer = cs.right;
          if (cs.left == null || cs.right == null) {
            // !cs.elmts.IsDefault, due to concurrent enumeration
            toVisit.Push(cs);
          } else {
            toVisit.Push(rightBuffer);
            toVisit.Push(leftBuffer);
          }
        } else {
          if (seq is Sequence<T> sq) {
            ansBuilder.AddRange(sq.ImmutableElements); // Optimized path for ImmutableArray
          } else {
            ansBuilder.AddRange(seq); // Slower path using IEnumerable
          }
        }
      }
      return ansBuilder.MoveToImmutable();
    }
  }

  public interface IPair<out A, out B> {
    A Car { get; }
    B Cdr { get; }
  }

  public class Pair<A, B> : IPair<A, B> {
    private A car;
    private B cdr;
    public A Car { get { return car; } }
    public B Cdr { get { return cdr; } }
    public Pair(A a, B b) {
      this.car = a;
      this.cdr = b;
    }
  }

  public class TypeDescriptor<T> {
    private readonly T initValue;
    public TypeDescriptor(T initValue) {
      this.initValue = initValue;
    }
    public T Default() {
      return initValue;
    }
  }

  public partial class Helpers {
    public static int GetHashCode<G>(G g) {
      return g == null ? 1001 : g.GetHashCode();
    }

    public static int ToIntChecked(BigInteger i, string msg) {
      if (i > Int32.MaxValue || i < Int32.MinValue) {
        if (msg == null) {
          msg = "value out of range for a 32-bit int";
        }

        throw new HaltException(msg + ": " + i);
      }
      return (int)i;
    }
    public static int ToIntChecked(long i, string msg) {
      if (i > Int32.MaxValue || i < Int32.MinValue) {
        if (msg == null) {
          msg = "value out of range for a 32-bit int";
        }

        throw new HaltException(msg + ": " + i);
      }
      return (int)i;
    }
    public static int ToIntChecked(int i, string msg) {
      return i;
    }

    public static string ToString<G>(G g) {
      if (g == null) {
        return "null";
      } else if (g is bool) {
        return (bool)(object)g ? "true" : "false";  // capitalize boolean literals like in Dafny
      } else if (g is Rune) {
        return "'" + EscapeCharacter((Rune)(object)g) + "'";
      } else {
        return g.ToString();
      }
    }

    public static string EscapeCharacter(Rune r) {
      switch (r.Value) {
        case '\n': return "\\n";
        case '\r': return "\\r";
        case '\t': return "\\t";
        case '\0': return "\\0";
        case '\'': return "\\'";
        case '\"': return "\\\"";
        case '\\': return "\\\\";
        default: return r.ToString();
      };
    }

    public static void Print<G>(G g) {
      System.Console.Write(ToString(g));
    }

    public static readonly TypeDescriptor<bool> BOOL = new TypeDescriptor<bool>(false);
    public static readonly TypeDescriptor<char> CHAR = new TypeDescriptor<char>('D');  // See CharType.DefaultValue in Dafny source code
    public static readonly TypeDescriptor<Rune> RUNE = new TypeDescriptor<Rune>(new Rune('D'));  // See CharType.DefaultValue in Dafny source code
    public static readonly TypeDescriptor<BigInteger> INT = new TypeDescriptor<BigInteger>(BigInteger.Zero);
    public static readonly TypeDescriptor<BigRational> REAL = new TypeDescriptor<BigRational>(BigRational.ZERO);
    public static readonly TypeDescriptor<byte> UINT8 = new TypeDescriptor<byte>(0);
    public static readonly TypeDescriptor<ushort> UINT16 = new TypeDescriptor<ushort>(0);
    public static readonly TypeDescriptor<uint> UINT32 = new TypeDescriptor<uint>(0);
    public static readonly TypeDescriptor<ulong> UINT64 = new TypeDescriptor<ulong>(0);

    public static TypeDescriptor<T> NULL<T>() where T : class {
      return new TypeDescriptor<T>(null);
    }

    public static TypeDescriptor<A[]> ARRAY<A>() {
      return new TypeDescriptor<A[]>(new A[0]);
    }

    public static bool Quantifier<T>(IEnumerable<T> vals, bool frall, System.Predicate<T> pred) {
      foreach (var u in vals) {
        if (pred(u) != frall) { return !frall; }
      }
      return frall;
    }
    // Enumerating other collections
    public static IEnumerable<bool> AllBooleans() {
      yield return false;
      yield return true;
    }
    public static IEnumerable<char> AllChars() {
      for (int i = 0; i < 0x1_0000; i++) {
        yield return (char)i;
      }
    }
    public static IEnumerable<Rune> AllUnicodeChars() {
      for (int i = 0; i < 0xD800; i++) {
        yield return new Rune(i);
      }
      for (int i = 0xE000; i < 0x11_0000; i++) {
        yield return new Rune(i);
      }
    }
    public static IEnumerable<BigInteger> AllIntegers() {
      yield return new BigInteger(0);
      for (var j = new BigInteger(1); ; j++) {
        yield return j;
        yield return -j;
      }
    }
    public static IEnumerable<BigInteger> IntegerRange(Nullable<BigInteger> lo, Nullable<BigInteger> hi) {
      if (lo == null) {
        for (var j = (BigInteger)hi; true;) {
          j--;
          yield return j;
        }
      } else if (hi == null) {
        for (var j = (BigInteger)lo; true; j++) {
          yield return j;
        }
      } else {
        for (var j = (BigInteger)lo; j < hi; j++) {
          yield return j;
        }
      }
    }
    public static IEnumerable<T> SingleValue<T>(T e) {
      yield return e;
    }
    // pre: b != 0
    // post: result == a/b, as defined by Euclidean Division (http://en.wikipedia.org/wiki/Modulo_operation)
    public static sbyte EuclideanDivision_sbyte(sbyte a, sbyte b) {
      return (sbyte)EuclideanDivision_int(a, b);
    }
    public static short EuclideanDivision_short(short a, short b) {
      return (short)EuclideanDivision_int(a, b);
    }
    public static int EuclideanDivision_int(int a, int b) {
      if (0 <= a) {
        if (0 <= b) {
          // +a +b: a/b
          return (int)(((uint)(a)) / ((uint)(b)));
        } else {
          // +a -b: -(a/(-b))
          return -((int)(((uint)(a)) / ((uint)(unchecked(-b)))));
        }
      } else {
        if (0 <= b) {
          // -a +b: -((-a-1)/b) - 1
          return -((int)(((uint)(-(a + 1))) / ((uint)(b)))) - 1;
        } else {
          // -a -b: ((-a-1)/(-b)) + 1
          return ((int)(((uint)(-(a + 1))) / ((uint)(unchecked(-b))))) + 1;
        }
      }
    }
    public static long EuclideanDivision_long(long a, long b) {
      if (0 <= a) {
        if (0 <= b) {
          // +a +b: a/b
          return (long)(((ulong)(a)) / ((ulong)(b)));
        } else {
          // +a -b: -(a/(-b))
          return -((long)(((ulong)(a)) / ((ulong)(unchecked(-b)))));
        }
      } else {
        if (0 <= b) {
          // -a +b: -((-a-1)/b) - 1
          return -((long)(((ulong)(-(a + 1))) / ((ulong)(b)))) - 1;
        } else {
          // -a -b: ((-a-1)/(-b)) + 1
          return ((long)(((ulong)(-(a + 1))) / ((ulong)(unchecked(-b))))) + 1;
        }
      }
    }
    public static BigInteger EuclideanDivision(BigInteger a, BigInteger b) {
      if (0 <= a.Sign) {
        if (0 <= b.Sign) {
          // +a +b: a/b
          return BigInteger.Divide(a, b);
        } else {
          // +a -b: -(a/(-b))
          return BigInteger.Negate(BigInteger.Divide(a, BigInteger.Negate(b)));
        }
      } else {
        if (0 <= b.Sign) {
          // -a +b: -((-a-1)/b) - 1
          return BigInteger.Negate(BigInteger.Divide(BigInteger.Negate(a) - 1, b)) - 1;
        } else {
          // -a -b: ((-a-1)/(-b)) + 1
          return BigInteger.Divide(BigInteger.Negate(a) - 1, BigInteger.Negate(b)) + 1;
        }
      }
    }
    // pre: b != 0
    // post: result == a%b, as defined by Euclidean Division (http://en.wikipedia.org/wiki/Modulo_operation)
    public static sbyte EuclideanModulus_sbyte(sbyte a, sbyte b) {
      return (sbyte)EuclideanModulus_int(a, b);
    }
    public static short EuclideanModulus_short(short a, short b) {
      return (short)EuclideanModulus_int(a, b);
    }
    public static int EuclideanModulus_int(int a, int b) {
      uint bp = (0 <= b) ? (uint)b : (uint)(unchecked(-b));
      if (0 <= a) {
        // +a: a % b'
        return (int)(((uint)a) % bp);
      } else {
        // c = ((-a) % b')
        // -a: b' - c if c > 0
        // -a: 0 if c == 0
        uint c = ((uint)(unchecked(-a))) % bp;
        return (int)(c == 0 ? c : bp - c);
      }
    }
    public static long EuclideanModulus_long(long a, long b) {
      ulong bp = (0 <= b) ? (ulong)b : (ulong)(unchecked(-b));
      if (0 <= a) {
        // +a: a % b'
        return (long)(((ulong)a) % bp);
      } else {
        // c = ((-a) % b')
        // -a: b' - c if c > 0
        // -a: 0 if c == 0
        ulong c = ((ulong)(unchecked(-a))) % bp;
        return (long)(c == 0 ? c : bp - c);
      }
    }
    public static BigInteger EuclideanModulus(BigInteger a, BigInteger b) {
      var bp = BigInteger.Abs(b);
      if (0 <= a.Sign) {
        // +a: a % b'
        return BigInteger.Remainder(a, bp);
      } else {
        // c = ((-a) % b')
        // -a: b' - c if c > 0
        // -a: 0 if c == 0
        var c = BigInteger.Remainder(BigInteger.Negate(a), bp);
        return c.IsZero ? c : BigInteger.Subtract(bp, c);
      }
    }

    public static U CastConverter<T, U>(T t) {
      return (U)(object)t;
    }

    public static Sequence<T> SeqFromArray<T>(T[] array) {
      return new ArraySequence<T>(array);
    }
    // In .NET version 4.5, it is possible to mark a method with "AggressiveInlining", which says to inline the
    // method if possible.  Method "ExpressionSequence" would be a good candidate for it:
    // [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static U ExpressionSequence<T, U>(T t, U u) {
      return u;
    }

    public static U Let<T, U>(T t, Func<T, U> f) {
      return f(t);
    }

    public static A Id<A>(A a) {
      return a;
    }

    public static void WithHaltHandling(Action action) {
      try {
        action();
      } catch (HaltException e) {
        Console.WriteLine("[Program halted] " + e.Message);
        // This is unfriendly given that Dafny's C# compiler will
        // invoke the compiled main method directly,
        // so we might be exiting the whole Dafny process here.
        // That's the best we can do until Dafny main methods support
        // a return value though (https://github.com/dafny-lang/dafny/issues/2699).
        // If we just set Environment.ExitCode here, the Dafny CLI
        // will just override that with 0.
        Environment.Exit(1);
      }
    }

    public static Rune AddRunes(Rune left, Rune right) {
      return (Rune)(left.Value + right.Value);
    }

    public static Rune SubtractRunes(Rune left, Rune right) {
      return (Rune)(left.Value - right.Value);
    }

    public static uint Bv32ShiftLeft(uint a, int amount) {
      return 32 <= amount ? 0 : a << amount;
    }
    public static ulong Bv64ShiftLeft(ulong a, int amount) {
      return 64 <= amount ? 0 : a << amount;
    }

    public static uint Bv32ShiftRight(uint a, int amount) {
      return 32 <= amount ? 0 : a >> amount;
    }
    public static ulong Bv64ShiftRight(ulong a, int amount) {
      return 64 <= amount ? 0 : a >> amount;
    }
  }

  public class BigOrdinal {
    public static bool IsLimit(BigInteger ord) {
      return ord == 0;
    }
    public static bool IsSucc(BigInteger ord) {
      return 0 < ord;
    }
    public static BigInteger Offset(BigInteger ord) {
      return ord;
    }
    public static bool IsNat(BigInteger ord) {
      return true;  // at run time, every ORDINAL is a natural number
    }
  }

  public struct BigRational {
    public static readonly BigRational ZERO = new BigRational(0);

    // We need to deal with the special case "num == 0 && den == 0", because
    // that's what C#'s default struct constructor will produce for BigRational. :(
    // To deal with it, we ignore "den" when "num" is 0.
    public readonly BigInteger num, den;  // invariant 1 <= den || (num == 0 && den == 0)

    public override string ToString() {
      if (num.IsZero || den.IsOne) {
        return string.Format("{0}.0", num);
      } else if (DividesAPowerOf10(den, out var factor, out var log10)) {
        var n = num * factor;
        string sign;
        string digits;
        if (n.Sign < 0) {
          sign = "-"; digits = (-n).ToString();
        } else {
          sign = ""; digits = n.ToString();
        }
        if (log10 < digits.Length) {
          var digitCount = digits.Length - log10;
          return string.Format("{0}{1}.{2}", sign, digits.Substring(0, digitCount), digits.Substring(digitCount));
        } else {
          return string.Format("{0}0.{1}{2}", sign, new string('0', log10 - digits.Length), digits);
        }
      } else {
        return string.Format("({0}.0 / {1}.0)", num, den);
      }
    }
    public static bool IsPowerOf10(BigInteger x, out int log10) {
      log10 = 0;
      if (x.IsZero) {
        return false;
      }
      while (true) {  // invariant: x != 0 && x * 10^log10 == old(x)
        if (x.IsOne) {
          return true;
        } else if (x % 10 == 0) {
          log10++;
          x /= 10;
        } else {
          return false;
        }
      }
    }
    /// <summary>
    /// If this method return true, then
    ///     10^log10 == factor * i
    /// Otherwise, factor and log10 should not be used.
    /// </summary>
    public static bool DividesAPowerOf10(BigInteger i, out BigInteger factor, out int log10) {
      factor = BigInteger.One;
      log10 = 0;
      if (i <= 0) {
        return false;
      }

      BigInteger ten = 10;
      BigInteger five = 5;
      BigInteger two = 2;

      // invariant: 1 <= i && i * 10^log10 == factor * old(i)
      while (i % ten == 0) {
        i /= ten;
        log10++;
      }

      while (i % five == 0) {
        i /= five;
        factor *= two;
        log10++;
      }
      while (i % two == 0) {
        i /= two;
        factor *= five;
        log10++;
      }

      return i == BigInteger.One;
    }

    public BigRational(int n) {
      num = new BigInteger(n);
      den = BigInteger.One;
    }
    public BigRational(uint n) {
      num = new BigInteger(n);
      den = BigInteger.One;
    }
    public BigRational(long n) {
      num = new BigInteger(n);
      den = BigInteger.One;
    }
    public BigRational(ulong n) {
      num = new BigInteger(n);
      den = BigInteger.One;
    }
    public BigRational(BigInteger n, BigInteger d) {
      // requires 1 <= d
      num = n;
      den = d;
    }
    /// <summary>
    /// Construct an exact rational representation of a double value.
    /// Throw an exception on NaN or infinite values. Does not support
    /// subnormal values, though it would be possible to extend it to.
    /// </summary>
    public BigRational(double n) {
      if (Double.IsNaN(n)) {
        throw new ArgumentException("Can't convert NaN to a rational.");
      }
      if (Double.IsInfinity(n)) {
        throw new ArgumentException(
          "Can't convert +/- infinity to a rational.");
      }

      // Double-specific values
      const int exptBias = 1023;
      const ulong signMask = 0x8000000000000000;
      const ulong exptMask = 0x7FF0000000000000;
      const ulong mantMask = 0x000FFFFFFFFFFFFF;
      const int mantBits = 52;
      ulong bits = BitConverter.ToUInt64(BitConverter.GetBytes(n), 0);

      // Generic conversion
      bool isNeg = (bits & signMask) != 0;
      int expt = ((int)((bits & exptMask) >> mantBits)) - exptBias;
      var mant = (bits & mantMask);

      if (expt == -exptBias && mant != 0) {
        throw new ArgumentException(
          "Can't convert a subnormal value to a rational (yet).");
      }

      var one = BigInteger.One;
      var negFactor = isNeg ? BigInteger.Negate(one) : one;
      var two = new BigInteger(2);
      var exptBI = BigInteger.Pow(two, Math.Abs(expt));
      var twoToMantBits = BigInteger.Pow(two, mantBits);
      var mantNum = negFactor * (twoToMantBits + new BigInteger(mant));
      if (expt == -exptBias && mant == 0) {
        num = den = 0;
      } else if (expt < 0) {
        num = mantNum;
        den = twoToMantBits * exptBI;
      } else {
        num = exptBI * mantNum;
        den = twoToMantBits;
      }
    }
    public BigInteger ToBigInteger() {
      if (num.IsZero || den.IsOne) {
        return num;
      } else if (0 < num.Sign) {
        return num / den;
      } else {
        return (num - den + 1) / den;
      }
    }

    public bool IsInteger() {
      var floored = new BigRational(this.ToBigInteger(), BigInteger.One);
      return this == floored;
    }

    /// <summary>
    /// Returns values such that aa/dd == a and bb/dd == b.
    /// </summary>
    private static void Normalize(BigRational a, BigRational b, out BigInteger aa, out BigInteger bb, out BigInteger dd) {
      if (a.num.IsZero) {
        aa = a.num;
        bb = b.num;
        dd = b.den;
      } else if (b.num.IsZero) {
        aa = a.num;
        dd = a.den;
        bb = b.num;
      } else {
        var gcd = BigInteger.GreatestCommonDivisor(a.den, b.den);
        var xx = a.den / gcd;
        var yy = b.den / gcd;
        // We now have a == a.num / (xx * gcd) and b == b.num / (yy * gcd).
        aa = a.num * yy;
        bb = b.num * xx;
        dd = a.den * yy;
      }
    }
    public int CompareTo(BigRational that) {
      // simple things first
      int asign = this.num.Sign;
      int bsign = that.num.Sign;
      if (asign < 0 && 0 <= bsign) {
        return -1;
      } else if (asign <= 0 && 0 < bsign) {
        return -1;
      } else if (bsign < 0 && 0 <= asign) {
        return 1;
      } else if (bsign <= 0 && 0 < asign) {
        return 1;
      }

      Normalize(this, that, out var aa, out var bb, out var dd);
      return aa.CompareTo(bb);
    }
    public int Sign {
      get {
        return num.Sign;
      }
    }
    public override int GetHashCode() {
      return num.GetHashCode() + 29 * den.GetHashCode();
    }
    public override bool Equals(object obj) {
      if (obj is BigRational) {
        return this == (BigRational)obj;
      } else {
        return false;
      }
    }
    public static bool operator ==(BigRational a, BigRational b) {
      return a.CompareTo(b) == 0;
    }
    public static bool operator !=(BigRational a, BigRational b) {
      return a.CompareTo(b) != 0;
    }
    public static bool operator >(BigRational a, BigRational b) {
      return a.CompareTo(b) > 0;
    }
    public static bool operator >=(BigRational a, BigRational b) {
      return a.CompareTo(b) >= 0;
    }
    public static bool operator <(BigRational a, BigRational b) {
      return a.CompareTo(b) < 0;
    }
    public static bool operator <=(BigRational a, BigRational b) {
      return a.CompareTo(b) <= 0;
    }
    public static BigRational operator +(BigRational a, BigRational b) {
      Normalize(a, b, out var aa, out var bb, out var dd);
      return new BigRational(aa + bb, dd);
    }
    public static BigRational operator -(BigRational a, BigRational b) {
      Normalize(a, b, out var aa, out var bb, out var dd);
      return new BigRational(aa - bb, dd);
    }
    public static BigRational operator -(BigRational a) {
      return new BigRational(-a.num, a.den);
    }
    public static BigRational operator *(BigRational a, BigRational b) {
      return new BigRational(a.num * b.num, a.den * b.den);
    }
    public static BigRational operator /(BigRational a, BigRational b) {
      // Compute the reciprocal of b
      BigRational bReciprocal;
      if (0 < b.num.Sign) {
        bReciprocal = new BigRational(b.den, b.num);
      } else {
        // this is the case b.num < 0
        bReciprocal = new BigRational(-b.den, -b.num);
      }
      return a * bReciprocal;
    }
  }

  public class HaltException : Exception {
    public HaltException(object message) : base(message.ToString()) {
    }
  }
}
// Dafny program systemModulePopulator.dfy compiled into C#
// To recompile, you will need the libraries
//     System.Runtime.Numerics.dll System.Collections.Immutable.dll
// but the 'dotnet' tool in .NET should pick those up automatically.
// Optionally, you may want to include compiler switches like
//     /debug /nowarn:162,164,168,183,219,436,1717,1718

#if ISDAFNYRUNTIMELIB
using System;
using System.Numerics;
using System.Collections;
#endif
#if ISDAFNYRUNTIMELIB
namespace Dafny {
  internal class ArrayHelpers {
    public static T[] InitNewArray1<T>(T z, BigInteger size0) {
      int s0 = (int)size0;
      T[] a = new T[s0];
      for (int i0 = 0; i0 < s0; i0++) {
        a[i0] = z;
      }
      return a;
    }
    public static T[,] InitNewArray2<T>(T z, BigInteger size0, BigInteger size1) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      T[,] a = new T[s0,s1];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          a[i0,i1] = z;
        }
      }
      return a;
    }
    public static T[,,] InitNewArray3<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      T[,,] a = new T[s0,s1,s2];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            a[i0,i1,i2] = z;
          }
        }
      }
      return a;
    }
    public static T[,,,] InitNewArray4<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      T[,,,] a = new T[s0,s1,s2,s3];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              a[i0,i1,i2,i3] = z;
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,] InitNewArray5<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      T[,,,,] a = new T[s0,s1,s2,s3,s4];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                a[i0,i1,i2,i3,i4] = z;
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,] InitNewArray6<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      T[,,,,,] a = new T[s0,s1,s2,s3,s4,s5];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  a[i0,i1,i2,i3,i4,i5] = z;
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,] InitNewArray7<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      T[,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    a[i0,i1,i2,i3,i4,i5,i6] = z;
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,] InitNewArray8<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      T[,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      a[i0,i1,i2,i3,i4,i5,i6,i7] = z;
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,] InitNewArray9<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      T[,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        a[i0,i1,i2,i3,i4,i5,i6,i7,i8] = z;
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,] InitNewArray10<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      T[,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9] = z;
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,] InitNewArray11<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      T[,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10] = z;
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,] InitNewArray12<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      T[,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11] = z;
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,,] InitNewArray13<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11, BigInteger size12) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      int s12 = (int)size12;
      T[,,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              for (int i12 = 0; i12 < s12; i12++) {
                                a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12] = z;
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,,,] InitNewArray14<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11, BigInteger size12, BigInteger size13) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      int s12 = (int)size12;
      int s13 = (int)size13;
      T[,,,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              for (int i12 = 0; i12 < s12; i12++) {
                                for (int i13 = 0; i13 < s13; i13++) {
                                  a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,i13] = z;
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,,,,] InitNewArray15<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11, BigInteger size12, BigInteger size13, BigInteger size14) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      int s12 = (int)size12;
      int s13 = (int)size13;
      int s14 = (int)size14;
      T[,,,,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              for (int i12 = 0; i12 < s12; i12++) {
                                for (int i13 = 0; i13 < s13; i13++) {
                                  for (int i14 = 0; i14 < s14; i14++) {
                                    a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,i13,i14] = z;
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
    public static T[,,,,,,,,,,,,,,,] InitNewArray16<T>(T z, BigInteger size0, BigInteger size1, BigInteger size2, BigInteger size3, BigInteger size4, BigInteger size5, BigInteger size6, BigInteger size7, BigInteger size8, BigInteger size9, BigInteger size10, BigInteger size11, BigInteger size12, BigInteger size13, BigInteger size14, BigInteger size15) {
      int s0 = (int)size0;
      int s1 = (int)size1;
      int s2 = (int)size2;
      int s3 = (int)size3;
      int s4 = (int)size4;
      int s5 = (int)size5;
      int s6 = (int)size6;
      int s7 = (int)size7;
      int s8 = (int)size8;
      int s9 = (int)size9;
      int s10 = (int)size10;
      int s11 = (int)size11;
      int s12 = (int)size12;
      int s13 = (int)size13;
      int s14 = (int)size14;
      int s15 = (int)size15;
      T[,,,,,,,,,,,,,,,] a = new T[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15];
      for (int i0 = 0; i0 < s0; i0++) {
        for (int i1 = 0; i1 < s1; i1++) {
          for (int i2 = 0; i2 < s2; i2++) {
            for (int i3 = 0; i3 < s3; i3++) {
              for (int i4 = 0; i4 < s4; i4++) {
                for (int i5 = 0; i5 < s5; i5++) {
                  for (int i6 = 0; i6 < s6; i6++) {
                    for (int i7 = 0; i7 < s7; i7++) {
                      for (int i8 = 0; i8 < s8; i8++) {
                        for (int i9 = 0; i9 < s9; i9++) {
                          for (int i10 = 0; i10 < s10; i10++) {
                            for (int i11 = 0; i11 < s11; i11++) {
                              for (int i12 = 0; i12 < s12; i12++) {
                                for (int i13 = 0; i13 < s13; i13++) {
                                  for (int i14 = 0; i14 < s14; i14++) {
                                    for (int i15 = 0; i15 < s15; i15++) {
                                      a[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,i13,i14,i15] = z;
                                    }
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      return a;
    }
  }
} // end of namespace Dafny
internal static class FuncExtensions {
  public static Func<UResult> DowncastClone<TResult, UResult>(this Func<TResult> F, Func<TResult, UResult> ResConv) {
    return () => ResConv(F());
  }
  public static Func<U, UResult> DowncastClone<T, TResult, U, UResult>(this Func<T, TResult> F, Func<U, T> ArgConv, Func<TResult, UResult> ResConv) {
    return arg => ResConv(F(ArgConv(arg)));
  }
  public static Func<U1, U2, UResult> DowncastClone<T1, T2, TResult, U1, U2, UResult>(this Func<T1, T2, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<TResult, UResult> ResConv) {
    return (arg1, arg2) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2)));
  }
  public static Func<U1, U2, U3, UResult> DowncastClone<T1, T2, T3, TResult, U1, U2, U3, UResult>(this Func<T1, T2, T3, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3)));
  }
  public static Func<U1, U2, U3, U4, UResult> DowncastClone<T1, T2, T3, T4, TResult, U1, U2, U3, U4, UResult>(this Func<T1, T2, T3, T4, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4)));
  }
  public static Func<U1, U2, U3, U4, U5, UResult> DowncastClone<T1, T2, T3, T4, T5, TResult, U1, U2, U3, U4, U5, UResult>(this Func<T1, T2, T3, T4, T5, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, TResult, U1, U2, U3, U4, U5, U6, UResult>(this Func<T1, T2, T3, T4, T5, T6, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, TResult, U1, U2, U3, U4, U5, U6, U7, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, TResult, U1, U2, U3, U4, U5, U6, U7, U8, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<U13, T13> ArgConv13, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12, arg13) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12), ArgConv13(arg13)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<U13, T13> ArgConv13, Func<U14, T14> ArgConv14, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12, arg13, arg14) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12), ArgConv13(arg13), ArgConv14(arg14)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<U13, T13> ArgConv13, Func<U14, T14> ArgConv14, Func<U15, T15> ArgConv15, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12, arg13, arg14, arg15) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12), ArgConv13(arg13), ArgConv14(arg14), ArgConv15(arg15)));
  }
  public static Func<U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, U16, UResult> DowncastClone<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, TResult, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, U16, UResult>(this Func<T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<U5, T5> ArgConv5, Func<U6, T6> ArgConv6, Func<U7, T7> ArgConv7, Func<U8, T8> ArgConv8, Func<U9, T9> ArgConv9, Func<U10, T10> ArgConv10, Func<U11, T11> ArgConv11, Func<U12, T12> ArgConv12, Func<U13, T13> ArgConv13, Func<U14, T14> ArgConv14, Func<U15, T15> ArgConv15, Func<U16, T16> ArgConv16, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, arg9, arg10, arg11, arg12, arg13, arg14, arg15, arg16) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4), ArgConv5(arg5), ArgConv6(arg6), ArgConv7(arg7), ArgConv8(arg8), ArgConv9(arg9), ArgConv10(arg10), ArgConv11(arg11), ArgConv12(arg12), ArgConv13(arg13), ArgConv14(arg14), ArgConv15(arg15), ArgConv16(arg16)));
  }
}
// end of class FuncExtensions
#endif
namespace _System {

  public partial class nat {
    private static readonly Dafny.TypeDescriptor<BigInteger> _TYPE = new Dafny.TypeDescriptor<BigInteger>(BigInteger.Zero);
    public static Dafny.TypeDescriptor<BigInteger> _TypeDescriptor() {
      return _TYPE;
    }
    public static bool _Is(BigInteger __source) {
      BigInteger _0_x = __source;
      return (_0_x).Sign != -1;
    }
  }

  public interface _ITuple2<out T0, out T1> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    _ITuple2<__T0, __T1> DowncastClone<__T0, __T1>(Func<T0, __T0> converter0, Func<T1, __T1> converter1);
  }
  public class Tuple2<T0, T1> : _ITuple2<T0, T1> {
    public readonly T0 __0;
    public readonly T1 __1;
    public Tuple2(T0 _0, T1 _1) {
      this.__0 = _0;
      this.__1 = _1;
    }
    public _ITuple2<__T0, __T1> DowncastClone<__T0, __T1>(Func<T0, __T0> converter0, Func<T1, __T1> converter1) {
      if (this is _ITuple2<__T0, __T1> dt) { return dt; }
      return new Tuple2<__T0, __T1>(converter0(__0), converter1(__1));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple2<T0, T1>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ")";
      return s;
    }
    public static _System._ITuple2<T0, T1> Default(T0 _default_T0, T1 _default_T1) {
      return create(_default_T0, _default_T1);
    }
    public static Dafny.TypeDescriptor<_System._ITuple2<T0, T1>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1) {
      return new Dafny.TypeDescriptor<_System._ITuple2<T0, T1>>(_System.Tuple2<T0, T1>.Default(_td_T0.Default(), _td_T1.Default()));
    }
    public static _ITuple2<T0, T1> create(T0 _0, T1 _1) {
      return new Tuple2<T0, T1>(_0, _1);
    }
    public static _ITuple2<T0, T1> create____hMake2(T0 _0, T1 _1) {
      return create(_0, _1);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
  }

  public interface _ITuple0 {
    _ITuple0 DowncastClone();
  }
  public class Tuple0 : _ITuple0 {
    public Tuple0() {
    }
    public _ITuple0 DowncastClone() {
      if (this is _ITuple0 dt) { return dt; }
      return new Tuple0();
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple0;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      return "()";
    }
    private static readonly _System._ITuple0 theDefault = create();
    public static _System._ITuple0 Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<_System._ITuple0> _TYPE = new Dafny.TypeDescriptor<_System._ITuple0>(_System.Tuple0.Default());
    public static Dafny.TypeDescriptor<_System._ITuple0> _TypeDescriptor() {
      return _TYPE;
    }
    public static _ITuple0 create() {
      return new Tuple0();
    }
    public static _ITuple0 create____hMake0() {
      return create();
    }
    public static System.Collections.Generic.IEnumerable<_ITuple0> AllSingletonConstructors {
      get {
        yield return Tuple0.create();
      }
    }
  }

  public interface _ITuple1<out T0> {
    T0 dtor__0 { get; }
    _ITuple1<__T0> DowncastClone<__T0>(Func<T0, __T0> converter0);
  }
  public class Tuple1<T0> : _ITuple1<T0> {
    public readonly T0 __0;
    public Tuple1(T0 _0) {
      this.__0 = _0;
    }
    public _ITuple1<__T0> DowncastClone<__T0>(Func<T0, __T0> converter0) {
      if (this is _ITuple1<__T0> dt) { return dt; }
      return new Tuple1<__T0>(converter0(__0));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple1<T0>;
      return oth != null && object.Equals(this.__0, oth.__0);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ")";
      return s;
    }
    public static _System._ITuple1<T0> Default(T0 _default_T0) {
      return create(_default_T0);
    }
    public static Dafny.TypeDescriptor<_System._ITuple1<T0>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0) {
      return new Dafny.TypeDescriptor<_System._ITuple1<T0>>(_System.Tuple1<T0>.Default(_td_T0.Default()));
    }
    public static _ITuple1<T0> create(T0 _0) {
      return new Tuple1<T0>(_0);
    }
    public static _ITuple1<T0> create____hMake1(T0 _0) {
      return create(_0);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
  }

  public interface _ITuple3<out T0, out T1, out T2> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    _ITuple3<__T0, __T1, __T2> DowncastClone<__T0, __T1, __T2>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2);
  }
  public class Tuple3<T0, T1, T2> : _ITuple3<T0, T1, T2> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public Tuple3(T0 _0, T1 _1, T2 _2) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
    }
    public _ITuple3<__T0, __T1, __T2> DowncastClone<__T0, __T1, __T2>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2) {
      if (this is _ITuple3<__T0, __T1, __T2> dt) { return dt; }
      return new Tuple3<__T0, __T1, __T2>(converter0(__0), converter1(__1), converter2(__2));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple3<T0, T1, T2>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ")";
      return s;
    }
    public static _System._ITuple3<T0, T1, T2> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2) {
      return create(_default_T0, _default_T1, _default_T2);
    }
    public static Dafny.TypeDescriptor<_System._ITuple3<T0, T1, T2>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2) {
      return new Dafny.TypeDescriptor<_System._ITuple3<T0, T1, T2>>(_System.Tuple3<T0, T1, T2>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default()));
    }
    public static _ITuple3<T0, T1, T2> create(T0 _0, T1 _1, T2 _2) {
      return new Tuple3<T0, T1, T2>(_0, _1, _2);
    }
    public static _ITuple3<T0, T1, T2> create____hMake3(T0 _0, T1 _1, T2 _2) {
      return create(_0, _1, _2);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
  }

  public interface _ITuple4<out T0, out T1, out T2, out T3> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    _ITuple4<__T0, __T1, __T2, __T3> DowncastClone<__T0, __T1, __T2, __T3>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3);
  }
  public class Tuple4<T0, T1, T2, T3> : _ITuple4<T0, T1, T2, T3> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public Tuple4(T0 _0, T1 _1, T2 _2, T3 _3) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
    }
    public _ITuple4<__T0, __T1, __T2, __T3> DowncastClone<__T0, __T1, __T2, __T3>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3) {
      if (this is _ITuple4<__T0, __T1, __T2, __T3> dt) { return dt; }
      return new Tuple4<__T0, __T1, __T2, __T3>(converter0(__0), converter1(__1), converter2(__2), converter3(__3));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple4<T0, T1, T2, T3>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ")";
      return s;
    }
    public static _System._ITuple4<T0, T1, T2, T3> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3);
    }
    public static Dafny.TypeDescriptor<_System._ITuple4<T0, T1, T2, T3>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3) {
      return new Dafny.TypeDescriptor<_System._ITuple4<T0, T1, T2, T3>>(_System.Tuple4<T0, T1, T2, T3>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default()));
    }
    public static _ITuple4<T0, T1, T2, T3> create(T0 _0, T1 _1, T2 _2, T3 _3) {
      return new Tuple4<T0, T1, T2, T3>(_0, _1, _2, _3);
    }
    public static _ITuple4<T0, T1, T2, T3> create____hMake4(T0 _0, T1 _1, T2 _2, T3 _3) {
      return create(_0, _1, _2, _3);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
  }

  public interface _ITuple5<out T0, out T1, out T2, out T3, out T4> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    _ITuple5<__T0, __T1, __T2, __T3, __T4> DowncastClone<__T0, __T1, __T2, __T3, __T4>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4);
  }
  public class Tuple5<T0, T1, T2, T3, T4> : _ITuple5<T0, T1, T2, T3, T4> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public Tuple5(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
    }
    public _ITuple5<__T0, __T1, __T2, __T3, __T4> DowncastClone<__T0, __T1, __T2, __T3, __T4>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4) {
      if (this is _ITuple5<__T0, __T1, __T2, __T3, __T4> dt) { return dt; }
      return new Tuple5<__T0, __T1, __T2, __T3, __T4>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple5<T0, T1, T2, T3, T4>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ")";
      return s;
    }
    public static _System._ITuple5<T0, T1, T2, T3, T4> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4);
    }
    public static Dafny.TypeDescriptor<_System._ITuple5<T0, T1, T2, T3, T4>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4) {
      return new Dafny.TypeDescriptor<_System._ITuple5<T0, T1, T2, T3, T4>>(_System.Tuple5<T0, T1, T2, T3, T4>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default()));
    }
    public static _ITuple5<T0, T1, T2, T3, T4> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4) {
      return new Tuple5<T0, T1, T2, T3, T4>(_0, _1, _2, _3, _4);
    }
    public static _ITuple5<T0, T1, T2, T3, T4> create____hMake5(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4) {
      return create(_0, _1, _2, _3, _4);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
  }

  public interface _ITuple6<out T0, out T1, out T2, out T3, out T4, out T5> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    _ITuple6<__T0, __T1, __T2, __T3, __T4, __T5> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5);
  }
  public class Tuple6<T0, T1, T2, T3, T4, T5> : _ITuple6<T0, T1, T2, T3, T4, T5> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public Tuple6(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
    }
    public _ITuple6<__T0, __T1, __T2, __T3, __T4, __T5> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5) {
      if (this is _ITuple6<__T0, __T1, __T2, __T3, __T4, __T5> dt) { return dt; }
      return new Tuple6<__T0, __T1, __T2, __T3, __T4, __T5>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple6<T0, T1, T2, T3, T4, T5>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ")";
      return s;
    }
    public static _System._ITuple6<T0, T1, T2, T3, T4, T5> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5);
    }
    public static Dafny.TypeDescriptor<_System._ITuple6<T0, T1, T2, T3, T4, T5>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5) {
      return new Dafny.TypeDescriptor<_System._ITuple6<T0, T1, T2, T3, T4, T5>>(_System.Tuple6<T0, T1, T2, T3, T4, T5>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default()));
    }
    public static _ITuple6<T0, T1, T2, T3, T4, T5> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5) {
      return new Tuple6<T0, T1, T2, T3, T4, T5>(_0, _1, _2, _3, _4, _5);
    }
    public static _ITuple6<T0, T1, T2, T3, T4, T5> create____hMake6(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5) {
      return create(_0, _1, _2, _3, _4, _5);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
  }

  public interface _ITuple7<out T0, out T1, out T2, out T3, out T4, out T5, out T6> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    _ITuple7<__T0, __T1, __T2, __T3, __T4, __T5, __T6> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6);
  }
  public class Tuple7<T0, T1, T2, T3, T4, T5, T6> : _ITuple7<T0, T1, T2, T3, T4, T5, T6> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public Tuple7(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
    }
    public _ITuple7<__T0, __T1, __T2, __T3, __T4, __T5, __T6> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6) {
      if (this is _ITuple7<__T0, __T1, __T2, __T3, __T4, __T5, __T6> dt) { return dt; }
      return new Tuple7<__T0, __T1, __T2, __T3, __T4, __T5, __T6>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple7<T0, T1, T2, T3, T4, T5, T6>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ")";
      return s;
    }
    public static _System._ITuple7<T0, T1, T2, T3, T4, T5, T6> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6);
    }
    public static Dafny.TypeDescriptor<_System._ITuple7<T0, T1, T2, T3, T4, T5, T6>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6) {
      return new Dafny.TypeDescriptor<_System._ITuple7<T0, T1, T2, T3, T4, T5, T6>>(_System.Tuple7<T0, T1, T2, T3, T4, T5, T6>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default()));
    }
    public static _ITuple7<T0, T1, T2, T3, T4, T5, T6> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6) {
      return new Tuple7<T0, T1, T2, T3, T4, T5, T6>(_0, _1, _2, _3, _4, _5, _6);
    }
    public static _ITuple7<T0, T1, T2, T3, T4, T5, T6> create____hMake7(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6) {
      return create(_0, _1, _2, _3, _4, _5, _6);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
  }

  public interface _ITuple8<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    _ITuple8<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7);
  }
  public class Tuple8<T0, T1, T2, T3, T4, T5, T6, T7> : _ITuple8<T0, T1, T2, T3, T4, T5, T6, T7> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public Tuple8(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
    }
    public _ITuple8<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7) {
      if (this is _ITuple8<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7> dt) { return dt; }
      return new Tuple8<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple8<T0, T1, T2, T3, T4, T5, T6, T7>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ")";
      return s;
    }
    public static _System._ITuple8<T0, T1, T2, T3, T4, T5, T6, T7> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7);
    }
    public static Dafny.TypeDescriptor<_System._ITuple8<T0, T1, T2, T3, T4, T5, T6, T7>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7) {
      return new Dafny.TypeDescriptor<_System._ITuple8<T0, T1, T2, T3, T4, T5, T6, T7>>(_System.Tuple8<T0, T1, T2, T3, T4, T5, T6, T7>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default()));
    }
    public static _ITuple8<T0, T1, T2, T3, T4, T5, T6, T7> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7) {
      return new Tuple8<T0, T1, T2, T3, T4, T5, T6, T7>(_0, _1, _2, _3, _4, _5, _6, _7);
    }
    public static _ITuple8<T0, T1, T2, T3, T4, T5, T6, T7> create____hMake8(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
  }

  public interface _ITuple9<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    _ITuple9<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8);
  }
  public class Tuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> : _ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public Tuple9(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
    }
    public _ITuple9<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8) {
      if (this is _ITuple9<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8> dt) { return dt; }
      return new Tuple9<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ")";
      return s;
    }
    public static _System._ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8);
    }
    public static Dafny.TypeDescriptor<_System._ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8) {
      return new Dafny.TypeDescriptor<_System._ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>>(_System.Tuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default()));
    }
    public static _ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8) {
      return new Tuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8>(_0, _1, _2, _3, _4, _5, _6, _7, _8);
    }
    public static _ITuple9<T0, T1, T2, T3, T4, T5, T6, T7, T8> create____hMake9(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
  }

  public interface _ITuple10<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    _ITuple10<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9);
  }
  public class Tuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> : _ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public Tuple10(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
    }
    public _ITuple10<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9) {
      if (this is _ITuple10<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9> dt) { return dt; }
      return new Tuple10<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ")";
      return s;
    }
    public static _System._ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9);
    }
    public static Dafny.TypeDescriptor<_System._ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9) {
      return new Dafny.TypeDescriptor<_System._ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>>(_System.Tuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default()));
    }
    public static _ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9) {
      return new Tuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9);
    }
    public static _ITuple10<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9> create____hMake10(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
  }

  public interface _ITuple11<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    _ITuple11<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10);
  }
  public class Tuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> : _ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public Tuple11(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
    }
    public _ITuple11<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10) {
      if (this is _ITuple11<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10> dt) { return dt; }
      return new Tuple11<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ")";
      return s;
    }
    public static _System._ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10);
    }
    public static Dafny.TypeDescriptor<_System._ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10) {
      return new Dafny.TypeDescriptor<_System._ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>>(_System.Tuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default()));
    }
    public static _ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10) {
      return new Tuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10);
    }
    public static _ITuple11<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10> create____hMake11(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
  }

  public interface _ITuple12<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    _ITuple12<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11);
  }
  public class Tuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> : _ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public Tuple12(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
    }
    public _ITuple12<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11) {
      if (this is _ITuple12<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11> dt) { return dt; }
      return new Tuple12<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ")";
      return s;
    }
    public static _System._ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11);
    }
    public static Dafny.TypeDescriptor<_System._ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11) {
      return new Dafny.TypeDescriptor<_System._ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>>(_System.Tuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default()));
    }
    public static _ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11) {
      return new Tuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11);
    }
    public static _ITuple12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> create____hMake12(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
  }

  public interface _ITuple13<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    _ITuple13<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12);
  }
  public class Tuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> : _ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public Tuple13(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
    }
    public _ITuple13<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12) {
      if (this is _ITuple13<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12> dt) { return dt; }
      return new Tuple13<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ")";
      return s;
    }
    public static _System._ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12);
    }
    public static Dafny.TypeDescriptor<_System._ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12) {
      return new Dafny.TypeDescriptor<_System._ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>>(_System.Tuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default()));
    }
    public static _ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12) {
      return new Tuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12);
    }
    public static _ITuple13<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12> create____hMake13(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
  }

  public interface _ITuple14<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    _ITuple14<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13);
  }
  public class Tuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> : _ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public Tuple14(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
    }
    public _ITuple14<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13) {
      if (this is _ITuple14<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13> dt) { return dt; }
      return new Tuple14<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ")";
      return s;
    }
    public static _System._ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13);
    }
    public static Dafny.TypeDescriptor<_System._ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13) {
      return new Dafny.TypeDescriptor<_System._ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>>(_System.Tuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default()));
    }
    public static _ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13) {
      return new Tuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13);
    }
    public static _ITuple14<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13> create____hMake14(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
  }

  public interface _ITuple15<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    _ITuple15<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14);
  }
  public class Tuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> : _ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public Tuple15(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
    }
    public _ITuple15<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14) {
      if (this is _ITuple15<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14> dt) { return dt; }
      return new Tuple15<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ")";
      return s;
    }
    public static _System._ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14);
    }
    public static Dafny.TypeDescriptor<_System._ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14) {
      return new Dafny.TypeDescriptor<_System._ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>>(_System.Tuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default()));
    }
    public static _ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14) {
      return new Tuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14);
    }
    public static _ITuple15<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14> create____hMake15(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
  }

  public interface _ITuple16<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    _ITuple16<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15);
  }
  public class Tuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> : _ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public Tuple16(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
    }
    public _ITuple16<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15) {
      if (this is _ITuple16<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15> dt) { return dt; }
      return new Tuple16<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ")";
      return s;
    }
    public static _System._ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15);
    }
    public static Dafny.TypeDescriptor<_System._ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15) {
      return new Dafny.TypeDescriptor<_System._ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>>(_System.Tuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default()));
    }
    public static _ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15) {
      return new Tuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15);
    }
    public static _ITuple16<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15> create____hMake16(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
  }

  public interface _ITuple17<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15, out T16> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    T16 dtor__16 { get; }
    _ITuple17<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16);
  }
  public class Tuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> : _ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public readonly T16 __16;
    public Tuple17(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
      this.__16 = _16;
    }
    public _ITuple17<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16) {
      if (this is _ITuple17<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16> dt) { return dt; }
      return new Tuple17<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15), converter16(__16));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15) && object.Equals(this.__16, oth.__16);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__16));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__16);
      s += ")";
      return s;
    }
    public static _System._ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15, T16 _default_T16) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15, _default_T16);
    }
    public static Dafny.TypeDescriptor<_System._ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15, Dafny.TypeDescriptor<T16> _td_T16) {
      return new Dafny.TypeDescriptor<_System._ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>>(_System.Tuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default(), _td_T16.Default()));
    }
    public static _ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16) {
      return new Tuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16);
    }
    public static _ITuple17<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16> create____hMake17(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
    public T16 dtor__16 {
      get {
        return this.__16;
      }
    }
  }

  public interface _ITuple18<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15, out T16, out T17> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    T16 dtor__16 { get; }
    T17 dtor__17 { get; }
    _ITuple18<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17);
  }
  public class Tuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> : _ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public readonly T16 __16;
    public readonly T17 __17;
    public Tuple18(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
      this.__16 = _16;
      this.__17 = _17;
    }
    public _ITuple18<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17) {
      if (this is _ITuple18<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17> dt) { return dt; }
      return new Tuple18<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15), converter16(__16), converter17(__17));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15) && object.Equals(this.__16, oth.__16) && object.Equals(this.__17, oth.__17);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__16));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__17));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__16);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__17);
      s += ")";
      return s;
    }
    public static _System._ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15, T16 _default_T16, T17 _default_T17) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15, _default_T16, _default_T17);
    }
    public static Dafny.TypeDescriptor<_System._ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15, Dafny.TypeDescriptor<T16> _td_T16, Dafny.TypeDescriptor<T17> _td_T17) {
      return new Dafny.TypeDescriptor<_System._ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>>(_System.Tuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default(), _td_T16.Default(), _td_T17.Default()));
    }
    public static _ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17) {
      return new Tuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17);
    }
    public static _ITuple18<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17> create____hMake18(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
    public T16 dtor__16 {
      get {
        return this.__16;
      }
    }
    public T17 dtor__17 {
      get {
        return this.__17;
      }
    }
  }

  public interface _ITuple19<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15, out T16, out T17, out T18> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    T16 dtor__16 { get; }
    T17 dtor__17 { get; }
    T18 dtor__18 { get; }
    _ITuple19<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17, Func<T18, __T18> converter18);
  }
  public class Tuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> : _ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public readonly T16 __16;
    public readonly T17 __17;
    public readonly T18 __18;
    public Tuple19(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
      this.__16 = _16;
      this.__17 = _17;
      this.__18 = _18;
    }
    public _ITuple19<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17, Func<T18, __T18> converter18) {
      if (this is _ITuple19<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18> dt) { return dt; }
      return new Tuple19<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15), converter16(__16), converter17(__17), converter18(__18));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15) && object.Equals(this.__16, oth.__16) && object.Equals(this.__17, oth.__17) && object.Equals(this.__18, oth.__18);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__16));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__17));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__18));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__16);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__17);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__18);
      s += ")";
      return s;
    }
    public static _System._ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15, T16 _default_T16, T17 _default_T17, T18 _default_T18) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15, _default_T16, _default_T17, _default_T18);
    }
    public static Dafny.TypeDescriptor<_System._ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15, Dafny.TypeDescriptor<T16> _td_T16, Dafny.TypeDescriptor<T17> _td_T17, Dafny.TypeDescriptor<T18> _td_T18) {
      return new Dafny.TypeDescriptor<_System._ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>>(_System.Tuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default(), _td_T16.Default(), _td_T17.Default(), _td_T18.Default()));
    }
    public static _ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18) {
      return new Tuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17, _18);
    }
    public static _ITuple19<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18> create____hMake19(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17, _18);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
    public T16 dtor__16 {
      get {
        return this.__16;
      }
    }
    public T17 dtor__17 {
      get {
        return this.__17;
      }
    }
    public T18 dtor__18 {
      get {
        return this.__18;
      }
    }
  }

  public interface _ITuple20<out T0, out T1, out T2, out T3, out T4, out T5, out T6, out T7, out T8, out T9, out T10, out T11, out T12, out T13, out T14, out T15, out T16, out T17, out T18, out T19> {
    T0 dtor__0 { get; }
    T1 dtor__1 { get; }
    T2 dtor__2 { get; }
    T3 dtor__3 { get; }
    T4 dtor__4 { get; }
    T5 dtor__5 { get; }
    T6 dtor__6 { get; }
    T7 dtor__7 { get; }
    T8 dtor__8 { get; }
    T9 dtor__9 { get; }
    T10 dtor__10 { get; }
    T11 dtor__11 { get; }
    T12 dtor__12 { get; }
    T13 dtor__13 { get; }
    T14 dtor__14 { get; }
    T15 dtor__15 { get; }
    T16 dtor__16 { get; }
    T17 dtor__17 { get; }
    T18 dtor__18 { get; }
    T19 dtor__19 { get; }
    _ITuple20<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17, Func<T18, __T18> converter18, Func<T19, __T19> converter19);
  }
  public class Tuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> : _ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> {
    public readonly T0 __0;
    public readonly T1 __1;
    public readonly T2 __2;
    public readonly T3 __3;
    public readonly T4 __4;
    public readonly T5 __5;
    public readonly T6 __6;
    public readonly T7 __7;
    public readonly T8 __8;
    public readonly T9 __9;
    public readonly T10 __10;
    public readonly T11 __11;
    public readonly T12 __12;
    public readonly T13 __13;
    public readonly T14 __14;
    public readonly T15 __15;
    public readonly T16 __16;
    public readonly T17 __17;
    public readonly T18 __18;
    public readonly T19 __19;
    public Tuple20(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18, T19 _19) {
      this.__0 = _0;
      this.__1 = _1;
      this.__2 = _2;
      this.__3 = _3;
      this.__4 = _4;
      this.__5 = _5;
      this.__6 = _6;
      this.__7 = _7;
      this.__8 = _8;
      this.__9 = _9;
      this.__10 = _10;
      this.__11 = _11;
      this.__12 = _12;
      this.__13 = _13;
      this.__14 = _14;
      this.__15 = _15;
      this.__16 = _16;
      this.__17 = _17;
      this.__18 = _18;
      this.__19 = _19;
    }
    public _ITuple20<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19> DowncastClone<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19>(Func<T0, __T0> converter0, Func<T1, __T1> converter1, Func<T2, __T2> converter2, Func<T3, __T3> converter3, Func<T4, __T4> converter4, Func<T5, __T5> converter5, Func<T6, __T6> converter6, Func<T7, __T7> converter7, Func<T8, __T8> converter8, Func<T9, __T9> converter9, Func<T10, __T10> converter10, Func<T11, __T11> converter11, Func<T12, __T12> converter12, Func<T13, __T13> converter13, Func<T14, __T14> converter14, Func<T15, __T15> converter15, Func<T16, __T16> converter16, Func<T17, __T17> converter17, Func<T18, __T18> converter18, Func<T19, __T19> converter19) {
      if (this is _ITuple20<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19> dt) { return dt; }
      return new Tuple20<__T0, __T1, __T2, __T3, __T4, __T5, __T6, __T7, __T8, __T9, __T10, __T11, __T12, __T13, __T14, __T15, __T16, __T17, __T18, __T19>(converter0(__0), converter1(__1), converter2(__2), converter3(__3), converter4(__4), converter5(__5), converter6(__6), converter7(__7), converter8(__8), converter9(__9), converter10(__10), converter11(__11), converter12(__12), converter13(__13), converter14(__14), converter15(__15), converter16(__16), converter17(__17), converter18(__18), converter19(__19));
    }
    public override bool Equals(object other) {
      var oth = other as _System.Tuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>;
      return oth != null && object.Equals(this.__0, oth.__0) && object.Equals(this.__1, oth.__1) && object.Equals(this.__2, oth.__2) && object.Equals(this.__3, oth.__3) && object.Equals(this.__4, oth.__4) && object.Equals(this.__5, oth.__5) && object.Equals(this.__6, oth.__6) && object.Equals(this.__7, oth.__7) && object.Equals(this.__8, oth.__8) && object.Equals(this.__9, oth.__9) && object.Equals(this.__10, oth.__10) && object.Equals(this.__11, oth.__11) && object.Equals(this.__12, oth.__12) && object.Equals(this.__13, oth.__13) && object.Equals(this.__14, oth.__14) && object.Equals(this.__15, oth.__15) && object.Equals(this.__16, oth.__16) && object.Equals(this.__17, oth.__17) && object.Equals(this.__18, oth.__18) && object.Equals(this.__19, oth.__19);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__0));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__1));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__2));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__3));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__4));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__5));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__6));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__7));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__8));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__9));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__10));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__11));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__12));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__13));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__14));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__15));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__16));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__17));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__18));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this.__19));
      return (int) hash;
    }
    public override string ToString() {
      string s = "";
      s += "(";
      s += Dafny.Helpers.ToString(this.__0);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__1);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__2);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__3);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__4);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__5);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__6);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__7);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__8);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__9);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__10);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__11);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__12);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__13);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__14);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__15);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__16);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__17);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__18);
      s += ", ";
      s += Dafny.Helpers.ToString(this.__19);
      s += ")";
      return s;
    }
    public static _System._ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> Default(T0 _default_T0, T1 _default_T1, T2 _default_T2, T3 _default_T3, T4 _default_T4, T5 _default_T5, T6 _default_T6, T7 _default_T7, T8 _default_T8, T9 _default_T9, T10 _default_T10, T11 _default_T11, T12 _default_T12, T13 _default_T13, T14 _default_T14, T15 _default_T15, T16 _default_T16, T17 _default_T17, T18 _default_T18, T19 _default_T19) {
      return create(_default_T0, _default_T1, _default_T2, _default_T3, _default_T4, _default_T5, _default_T6, _default_T7, _default_T8, _default_T9, _default_T10, _default_T11, _default_T12, _default_T13, _default_T14, _default_T15, _default_T16, _default_T17, _default_T18, _default_T19);
    }
    public static Dafny.TypeDescriptor<_System._ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>> _TypeDescriptor(Dafny.TypeDescriptor<T0> _td_T0, Dafny.TypeDescriptor<T1> _td_T1, Dafny.TypeDescriptor<T2> _td_T2, Dafny.TypeDescriptor<T3> _td_T3, Dafny.TypeDescriptor<T4> _td_T4, Dafny.TypeDescriptor<T5> _td_T5, Dafny.TypeDescriptor<T6> _td_T6, Dafny.TypeDescriptor<T7> _td_T7, Dafny.TypeDescriptor<T8> _td_T8, Dafny.TypeDescriptor<T9> _td_T9, Dafny.TypeDescriptor<T10> _td_T10, Dafny.TypeDescriptor<T11> _td_T11, Dafny.TypeDescriptor<T12> _td_T12, Dafny.TypeDescriptor<T13> _td_T13, Dafny.TypeDescriptor<T14> _td_T14, Dafny.TypeDescriptor<T15> _td_T15, Dafny.TypeDescriptor<T16> _td_T16, Dafny.TypeDescriptor<T17> _td_T17, Dafny.TypeDescriptor<T18> _td_T18, Dafny.TypeDescriptor<T19> _td_T19) {
      return new Dafny.TypeDescriptor<_System._ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>>(_System.Tuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>.Default(_td_T0.Default(), _td_T1.Default(), _td_T2.Default(), _td_T3.Default(), _td_T4.Default(), _td_T5.Default(), _td_T6.Default(), _td_T7.Default(), _td_T8.Default(), _td_T9.Default(), _td_T10.Default(), _td_T11.Default(), _td_T12.Default(), _td_T13.Default(), _td_T14.Default(), _td_T15.Default(), _td_T16.Default(), _td_T17.Default(), _td_T18.Default(), _td_T19.Default()));
    }
    public static _ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> create(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18, T19 _19) {
      return new Tuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19>(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17, _18, _19);
    }
    public static _ITuple20<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19> create____hMake20(T0 _0, T1 _1, T2 _2, T3 _3, T4 _4, T5 _5, T6 _6, T7 _7, T8 _8, T9 _9, T10 _10, T11 _11, T12 _12, T13 _13, T14 _14, T15 _15, T16 _16, T17 _17, T18 _18, T19 _19) {
      return create(_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17, _18, _19);
    }
    public T0 dtor__0 {
      get {
        return this.__0;
      }
    }
    public T1 dtor__1 {
      get {
        return this.__1;
      }
    }
    public T2 dtor__2 {
      get {
        return this.__2;
      }
    }
    public T3 dtor__3 {
      get {
        return this.__3;
      }
    }
    public T4 dtor__4 {
      get {
        return this.__4;
      }
    }
    public T5 dtor__5 {
      get {
        return this.__5;
      }
    }
    public T6 dtor__6 {
      get {
        return this.__6;
      }
    }
    public T7 dtor__7 {
      get {
        return this.__7;
      }
    }
    public T8 dtor__8 {
      get {
        return this.__8;
      }
    }
    public T9 dtor__9 {
      get {
        return this.__9;
      }
    }
    public T10 dtor__10 {
      get {
        return this.__10;
      }
    }
    public T11 dtor__11 {
      get {
        return this.__11;
      }
    }
    public T12 dtor__12 {
      get {
        return this.__12;
      }
    }
    public T13 dtor__13 {
      get {
        return this.__13;
      }
    }
    public T14 dtor__14 {
      get {
        return this.__14;
      }
    }
    public T15 dtor__15 {
      get {
        return this.__15;
      }
    }
    public T16 dtor__16 {
      get {
        return this.__16;
      }
    }
    public T17 dtor__17 {
      get {
        return this.__17;
      }
    }
    public T18 dtor__18 {
      get {
        return this.__18;
      }
    }
    public T19 dtor__19 {
      get {
        return this.__19;
      }
    }
  }
} // end of namespace _System
namespace Dafny {
  internal class ArrayHelpers {
    public static T[] InitNewArray1<T>(T z, BigInteger size0) {
      int s0 = (int)size0;
      T[] a = new T[s0];
      for (int i0 = 0; i0 < s0; i0++) {
        a[i0] = z;
      }
      return a;
    }
  }
} // end of namespace Dafny
internal static class FuncExtensions {
  public static Func<UResult> DowncastClone<TResult, UResult>(this Func<TResult> F, Func<TResult, UResult> ResConv) {
    return () => ResConv(F());
  }
  public static Func<U, UResult> DowncastClone<T, TResult, U, UResult>(this Func<T, TResult> F, Func<U, T> ArgConv, Func<TResult, UResult> ResConv) {
    return arg => ResConv(F(ArgConv(arg)));
  }
  public static Func<U1, U2, UResult> DowncastClone<T1, T2, TResult, U1, U2, UResult>(this Func<T1, T2, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<TResult, UResult> ResConv) {
    return (arg1, arg2) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2)));
  }
  public static Func<U1, U2, U3, UResult> DowncastClone<T1, T2, T3, TResult, U1, U2, U3, UResult>(this Func<T1, T2, T3, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3)));
  }
  public static Func<U1, U2, U3, U4, UResult> DowncastClone<T1, T2, T3, T4, TResult, U1, U2, U3, U4, UResult>(this Func<T1, T2, T3, T4, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<U3, T3> ArgConv3, Func<U4, T4> ArgConv4, Func<TResult, UResult> ResConv) {
    return (arg1, arg2, arg3, arg4) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2), ArgConv3(arg3), ArgConv4(arg4)));
  }
}
// end of class FuncExtensions
namespace WasteMeNotSpec {

  public partial class __default {
    public static bool ProdutoValido(Dafny.ISequence<Dafny.Rune> produto) {
      return (new BigInteger((produto).Count)).Sign == 1;
    }
    public static bool QuantidadeValida(BigInteger qtdKg) {
      return (qtdKg).Sign == 1;
    }
    public static bool PrecoValido(BigInteger precoCentimos) {
      return (precoCentimos).Sign != -1;
    }
    public static bool EOfertaGratuita(BigInteger precoCentimos) {
      return (precoCentimos).Sign == 0;
    }
    public static bool DataLimiteValida(BigInteger disponivelAte, BigInteger agora)
    {
      return (disponivelAte) > (agora);
    }
    public static Dafny.ISequence<Dafny.Rune> ResolverLocalRecolha(WasteMeNotSpec._IModoRecolha modo, Dafny.ISequence<Dafny.Rune> localQuinta)
    {
      WasteMeNotSpec._IModoRecolha _source0 = modo;
      {
        if (_source0.is_NaQuinta) {
          return localQuinta;
        }
      }
      {
        Dafny.ISequence<Dafny.Rune> _0_local = _source0.dtor_local;
        return _0_local;
      }
    }
    public static bool ModoRecolhaValido(WasteMeNotSpec._IModoRecolha modo, Dafny.ISequence<Dafny.Rune> localQuinta)
    {
      return (new BigInteger((WasteMeNotSpec.__default.ResolverLocalRecolha(modo, localQuinta)).Count)).Sign == 1;
    }
    public static bool TaxaEntregaValida(bool permiteEntrega, BigInteger taxaCentimos)
    {
      if (permiteEntrega) {
        return (taxaCentimos).Sign != -1;
      } else {
        return (taxaCentimos).Sign == 0;
      }
    }
    public static bool CamposRascunhoPreenchidos(WasteMeNotSpec._IRascunhoAnuncio r) {
      return ((((((r).dtor_produto).is_Some) && (((r).dtor_quantidadeKg).is_Some)) && (((r).dtor_precoCentimos).is_Some)) && (((r).dtor_modoRecolha).is_Some)) && (((r).dtor_disponivelAte).is_Some);
    }
    public static bool RascunhoCompletoEValido(WasteMeNotSpec._IRascunhoAnuncio r, WasteMeNotSpec._IUtilizador u, BigInteger agora)
    {
      return ((((((WasteMeNotSpec.__default.CamposRascunhoPreenchidos(r)) && (WasteMeNotSpec.__default.ProdutoValido(((r).dtor_produto).dtor_value))) && (WasteMeNotSpec.__default.QuantidadeValida(((r).dtor_quantidadeKg).dtor_value))) && (WasteMeNotSpec.__default.PrecoValido(((r).dtor_precoCentimos).dtor_value))) && (WasteMeNotSpec.__default.ModoRecolhaValido(((r).dtor_modoRecolha).dtor_value, (u).dtor_localQuinta))) && (WasteMeNotSpec.__default.TaxaEntregaValida((r).dtor_permiteEntrega, (r).dtor_taxaEntregaCentimos))) && (WasteMeNotSpec.__default.DataLimiteValida(((r).dtor_disponivelAte).dtor_value, agora));
    }
    public static bool AnuncioVisivelACompradores(WasteMeNotSpec._IAnuncio a, BigInteger agora)
    {
      return ((object.Equals((a).dtor_estado, WasteMeNotSpec.EstadoAnuncio.create_Ativo())) && (((a).dtor_qtdDisponivelKg).Sign == 1)) && (((a).dtor_disponivelAte) > (agora));
    }
    public static bool EncomendaAtiva(WasteMeNotSpec._IEncomenda e) {
      return (object.Equals((e).dtor_estado, WasteMeNotSpec.EstadoEncomenda.create_Pendente())) || (object.Equals((e).dtor_estado, WasteMeNotSpec.EstadoEncomenda.create_Confirmada()));
    }
    public static bool NotaEstrelasValida(BigInteger nota) {
      return ((BigInteger.One) <= (nota)) && ((nota) <= (new BigInteger(5)));
    }
    public static bool ParticipouNaEncomenda(Dafny.ISequence<Dafny.Rune> uid, WasteMeNotSpec._IEncomenda e)
    {
      return (((uid).Equals((e).dtor_compradorId)) || ((uid).Equals((e).dtor_produtorId))) || ((((e).dtor_transportadorId).is_Some) && ((uid).Equals(((e).dtor_transportadorId).dtor_value)));
    }
    public static bool NegociacaoAberta(WasteMeNotSpec._INegociacao n) {
      return (object.Equals((n).dtor_estado, WasteMeNotSpec.EstadoNegociacao.create_Aberta())) || (object.Equals((n).dtor_estado, WasteMeNotSpec.EstadoNegociacao.create_Contraproposta()));
    }
    public static WasteMeNotSpec._IRascunhoAnuncio RascunhoVazio(Dafny.ISequence<Dafny.Rune> produtorId) {
      return WasteMeNotSpec.RascunhoAnuncio.create(produtorId, false, WasteMeNotSpec.Option<Dafny.ISequence<Dafny.Rune>>.create_None(), WasteMeNotSpec.Option<BigInteger>.create_None(), WasteMeNotSpec.Option<BigInteger>.create_None(), WasteMeNotSpec.Option<WasteMeNotSpec._IModoRecolha>.create_None(), false, BigInteger.Zero, WasteMeNotSpec.Option<BigInteger>.create_None());
    }
    public static void Test__Cenario1__FluxoPrincipal__PublicarComFotografia()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale, Coimbra"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_okFoto;
      WasteMeNotSpec._IErroAnuncio _2_errFoto;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).AplicarSugestaoFoto(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.SugestaoFoto.create_Sugestao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(12)), out _out0, out _out1);
      _1_okFoto = _out0;
      _2_errFoto = _out1;
      bool _3_okConf;
      WasteMeNotSpec._IErroAnuncio _4_errConf;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(12), out _out2, out _out3);
      _3_okConf = _out2;
      _4_errConf = _out3;
      bool _5_okPreco;
      WasteMeNotSpec._IErroAnuncio _6_errPreco;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(120), out _out4, out _out5);
      _5_okPreco = _out4;
      _6_errPreco = _out5;
      bool _7_okRec;
      WasteMeNotSpec._IErroAnuncio _8_errRec;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out6, out _out7);
      _7_okRec = _out6;
      _8_errRec = _out7;
      bool _9_okPub;
      WasteMeNotSpec._IErroAnuncio _10_errPub;
      WasteMeNotSpec._IOption<BigInteger> _11_idOpt;
      bool _out8;
      WasteMeNotSpec._IErroAnuncio _out9;
      WasteMeNotSpec._IOption<BigInteger> _out10;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out8, out _out9, out _out10);
      _9_okPub = _out8;
      _10_errPub = _out9;
      _11_idOpt = _out10;
      BigInteger _12_id;
      _12_id = (_11_idOpt).dtor_value;
      Dafny.ISequence<BigInteger> _13_visiveis;
      Dafny.ISequence<BigInteger> _out11;
      _out11 = (_0_sys).ListarAnunciosVisiveis();
      _13_visiveis = _out11;
    }
    public static void Test__Cenario2__Alternativo__CorrigirProdutoSugerido()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_okFoto;
      WasteMeNotSpec._IErroAnuncio _2___v0;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).AplicarSugestaoFoto(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.SugestaoFoto.create_Sugestao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("limoes"), new BigInteger(5)), out _out0, out _out1);
      _1_okFoto = _out0;
      _2___v0 = _out1;
      bool _3_okCorr;
      WasteMeNotSpec._IErroAnuncio _4_errCorr;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(12), out _out2, out _out3);
      _3_okCorr = _out2;
      _4_errCorr = _out3;
      bool _5_okPreco;
      WasteMeNotSpec._IErroAnuncio _6___v1;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(120), out _out4, out _out5);
      _5_okPreco = _out4;
      _6___v1 = _out5;
      bool _7_okRec;
      WasteMeNotSpec._IErroAnuncio _8___v2;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out6, out _out7);
      _7_okRec = _out6;
      _8___v2 = _out7;
      bool _9_okPub;
      WasteMeNotSpec._IErroAnuncio _10___v3;
      WasteMeNotSpec._IOption<BigInteger> _11_idOpt;
      bool _out8;
      WasteMeNotSpec._IErroAnuncio _out9;
      WasteMeNotSpec._IOption<BigInteger> _out10;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out8, out _out9, out _out10);
      _9_okPub = _out8;
      _10___v3 = _out9;
      _11_idOpt = _out10;
      WasteMeNotSpec._IAnuncio _12_a;
      _12_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(_0_sys.anuncios,(_11_idOpt).dtor_value);
    }
    public static void Test__Cenario3__Excecao__FotografiaSemUtilidade()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_okPreco;
      WasteMeNotSpec._IErroAnuncio _2___v4;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(150), out _out0, out _out1);
      _1_okPreco = _out0;
      _2___v4 = _out1;
      bool _3_okRec;
      WasteMeNotSpec._IErroAnuncio _4___v5;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out2, out _out3);
      _3_okRec = _out2;
      _4___v5 = _out3;
      bool _5_okFoto;
      WasteMeNotSpec._IErroAnuncio _6_errFoto;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).AplicarSugestaoFoto(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.SugestaoFoto.create_SemSugestao(), out _out4, out _out5);
      _5_okFoto = _out4;
      _6_errFoto = _out5;
      bool _7_okManual;
      WasteMeNotSpec._IErroAnuncio _8_errManual;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("macas"), new BigInteger(8), out _out6, out _out7);
      _7_okManual = _out6;
      _8_errManual = _out7;
      bool _9_okPub;
      WasteMeNotSpec._IErroAnuncio _10_errPub;
      WasteMeNotSpec._IOption<BigInteger> _11_idOpt;
      bool _out8;
      WasteMeNotSpec._IErroAnuncio _out9;
      WasteMeNotSpec._IOption<BigInteger> _out10;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out8, out _out9, out _out10);
      _9_okPub = _out8;
      _10_errPub = _out9;
      _11_idOpt = _out10;
      WasteMeNotSpec._IAnuncio _12_a;
      _12_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(_0_sys.anuncios,(_11_idOpt).dtor_value);
    }
    public static void Test__Cenario4__Excecao__QuantidadeInvalida()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_okPreco;
      WasteMeNotSpec._IErroAnuncio _2___v6;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(120), out _out0, out _out1);
      _1_okPreco = _out0;
      _2___v6 = _out1;
      bool _3_okRec;
      WasteMeNotSpec._IErroAnuncio _4___v7;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out2, out _out3);
      _3_okRec = _out2;
      _4___v7 = _out3;
      bool _5_okZero;
      WasteMeNotSpec._IErroAnuncio _6_errZero;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), BigInteger.Zero, out _out4, out _out5);
      _5_okZero = _out4;
      _6_errZero = _out5;
      bool _7_okNeg;
      WasteMeNotSpec._IErroAnuncio _8_errNeg;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(-3), out _out6, out _out7);
      _7_okNeg = _out6;
      _8_errNeg = _out7;
      bool _9_okPub;
      WasteMeNotSpec._IErroAnuncio _10_errPub;
      WasteMeNotSpec._IOption<BigInteger> _11_idOpt;
      bool _out8;
      WasteMeNotSpec._IErroAnuncio _out9;
      WasteMeNotSpec._IOption<BigInteger> _out10;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out8, out _out9, out _out10);
      _9_okPub = _out8;
      _10_errPub = _out9;
      _11_idOpt = _out10;
    }
    public static void Test__Cenario5__Excecao__PrecoInvalido()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_okProd;
      WasteMeNotSpec._IErroAnuncio _2___v8;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(10), out _out0, out _out1);
      _1_okProd = _out0;
      _2___v8 = _out1;
      bool _3_okRec;
      WasteMeNotSpec._IErroAnuncio _4___v9;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out2, out _out3);
      _3_okRec = _out2;
      _4___v9 = _out3;
      bool _5_okPreco;
      WasteMeNotSpec._IErroAnuncio _6_errPreco;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(-50), out _out4, out _out5);
      _5_okPreco = _out4;
      _6_errPreco = _out5;
      bool _7_okPub;
      WasteMeNotSpec._IErroAnuncio _8_errPub;
      WasteMeNotSpec._IOption<BigInteger> _9_idOpt;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      WasteMeNotSpec._IOption<BigInteger> _out8;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out6, out _out7, out _out8);
      _7_okPub = _out6;
      _8_errPub = _out7;
      _9_idOpt = _out8;
    }
    public static void Test__Cenario6__Alternativo__OferecerProdutoGratuito()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_okProd;
      WasteMeNotSpec._IErroAnuncio _2___v10;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("figos"), new BigInteger(4), out _out0, out _out1);
      _1_okProd = _out0;
      _2___v10 = _out1;
      bool _3_okPreco;
      WasteMeNotSpec._IErroAnuncio _4_errPreco;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), BigInteger.Zero, out _out2, out _out3);
      _3_okPreco = _out2;
      _4_errPreco = _out3;
      bool _5_okRec;
      WasteMeNotSpec._IErroAnuncio _6___v11;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(20), out _out4, out _out5);
      _5_okRec = _out4;
      _6___v11 = _out5;
      bool _7_okPub;
      WasteMeNotSpec._IErroAnuncio _8_errPub;
      WasteMeNotSpec._IOption<BigInteger> _9_idOpt;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      WasteMeNotSpec._IOption<BigInteger> _out8;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out6, out _out7, out _out8);
      _7_okPub = _out6;
      _8_errPub = _out7;
      _9_idOpt = _out8;
      WasteMeNotSpec._IAnuncio _10_a;
      _10_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(_0_sys.anuncios,(_9_idOpt).dtor_value);
    }
    public static void Test__Cenario7__Excecao__PublicarSemRedeESincronizar()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_ok1;
      WasteMeNotSpec._IErroAnuncio _2___v12;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).AplicarSugestaoFoto(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.SugestaoFoto.create_Sugestao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(12)), out _out0, out _out1);
      _1_ok1 = _out0;
      _2___v12 = _out1;
      bool _3_ok2;
      WasteMeNotSpec._IErroAnuncio _4___v13;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(120), out _out2, out _out3);
      _3_ok2 = _out2;
      _4___v13 = _out3;
      bool _5_ok3;
      WasteMeNotSpec._IErroAnuncio _6___v14;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out4, out _out5);
      _5_ok3 = _out4;
      _6___v14 = _out5;
      bool _7_okPub;
      WasteMeNotSpec._IErroAnuncio _8_errPub;
      WasteMeNotSpec._IOption<BigInteger> _9_idOpt;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      WasteMeNotSpec._IOption<BigInteger> _out8;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), false, out _out6, out _out7, out _out8);
      _7_okPub = _out6;
      _8_errPub = _out7;
      _9_idOpt = _out8;
      BigInteger _10_id;
      _10_id = (_9_idOpt).dtor_value;
      (_0_sys).AvancarRelogioEExpirar(new BigInteger(2));
      bool _11_okSync;
      WasteMeNotSpec._IErroAnuncio _12_errSync;
      bool _out9;
      WasteMeNotSpec._IErroAnuncio _out10;
      (_0_sys).SincronizarAnuncioOffline(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _10_id, out _out9, out _out10);
      _11_okSync = _out9;
      _12_errSync = _out10;
    }
    public static void Test__Cenario8__Conflito__OfflineExpiradoDescartado()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_ok1;
      WasteMeNotSpec._IErroAnuncio _2___v15;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("morangos"), new BigInteger(3), out _out0, out _out1);
      _1_ok1 = _out0;
      _2___v15 = _out1;
      bool _3_ok2;
      WasteMeNotSpec._IErroAnuncio _4___v16;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(250), out _out2, out _out3);
      _3_ok2 = _out2;
      _4___v16 = _out3;
      bool _5_ok3;
      WasteMeNotSpec._IErroAnuncio _6___v17;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(20), out _out4, out _out5);
      _5_ok3 = _out4;
      _6___v17 = _out5;
      bool _7_okPub;
      WasteMeNotSpec._IErroAnuncio _8___v18;
      WasteMeNotSpec._IOption<BigInteger> _9_idOpt;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      WasteMeNotSpec._IOption<BigInteger> _out8;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), false, out _out6, out _out7, out _out8);
      _7_okPub = _out6;
      _8___v18 = _out7;
      _9_idOpt = _out8;
      BigInteger _10_id;
      _10_id = (_9_idOpt).dtor_value;
      (_0_sys).AvancarRelogioEExpirar(new BigInteger(15));
      bool _11_okSync;
      WasteMeNotSpec._IErroAnuncio _12_errSync;
      bool _out9;
      WasteMeNotSpec._IErroAnuncio _out10;
      (_0_sys).SincronizarAnuncioOffline(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _10_id, out _out9, out _out10);
      _11_okSync = _out9;
      _12_errSync = _out10;
      bool _13_okDesc;
      WasteMeNotSpec._IErroAnuncio _14_errDesc;
      bool _out11;
      WasteMeNotSpec._IErroAnuncio _out12;
      (_0_sys).DescartarAnuncioOffline(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _10_id, out _out11, out _out12);
      _13_okDesc = _out11;
      _14_errDesc = _out12;
    }
    public static void Test__Cenario9__PontoDeEncontroEEntregaComTaxa()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Rua Secreta da Quinta, 42"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_ok1;
      WasteMeNotSpec._IErroAnuncio _2___v19;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("tomates"), new BigInteger(6), out _out0, out _out1);
      _1_ok1 = _out0;
      _2___v19 = _out1;
      bool _3_ok2;
      WasteMeNotSpec._IErroAnuncio _4___v20;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(180), out _out2, out _out3);
      _3_ok2 = _out2;
      _4___v20 = _out3;
      bool _5_okBadLoc;
      WasteMeNotSpec._IErroAnuncio _6_errBadLoc;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_PontoEncontro(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("")), true, new BigInteger(300), new BigInteger(34), out _out4, out _out5);
      _5_okBadLoc = _out4;
      _6_errBadLoc = _out5;
      bool _7_okBadTax;
      WasteMeNotSpec._IErroAnuncio _8_errBadTax;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_PontoEncontro(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Largo da Igreja")), true, new BigInteger(-100), new BigInteger(34), out _out6, out _out7);
      _7_okBadTax = _out6;
      _8_errBadTax = _out7;
      bool _9_okRec;
      WasteMeNotSpec._IErroAnuncio _10_errRec;
      bool _out8;
      WasteMeNotSpec._IErroAnuncio _out9;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_PontoEncontro(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Largo da Igreja")), true, new BigInteger(300), new BigInteger(34), out _out8, out _out9);
      _9_okRec = _out8;
      _10_errRec = _out9;
      bool _11_okPub;
      WasteMeNotSpec._IErroAnuncio _12_errPub;
      WasteMeNotSpec._IOption<BigInteger> _13_idOpt;
      bool _out10;
      WasteMeNotSpec._IErroAnuncio _out11;
      WasteMeNotSpec._IOption<BigInteger> _out12;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out10, out _out11, out _out12);
      _11_okPub = _out10;
      _12_errPub = _out11;
      _13_idOpt = _out12;
      WasteMeNotSpec._IAnuncio _14_a;
      _14_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(_0_sys.anuncios,(_13_idOpt).dtor_value);
    }
    public static void Test__Cenario10__OrdemAlternativaPassosWhen()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1_okRec;
      WasteMeNotSpec._IErroAnuncio _2___v21;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out0, out _out1);
      _1_okRec = _out0;
      _2___v21 = _out1;
      bool _3_okPreco;
      WasteMeNotSpec._IErroAnuncio _4___v22;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(120), out _out2, out _out3);
      _3_okPreco = _out2;
      _4___v22 = _out3;
      bool _5_okProd;
      WasteMeNotSpec._IErroAnuncio _6___v23;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(12), out _out4, out _out5);
      _5_okProd = _out4;
      _6___v23 = _out5;
      bool _7_okPub;
      WasteMeNotSpec._IErroAnuncio _8_errPub;
      WasteMeNotSpec._IOption<BigInteger> _9_idOpt;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      WasteMeNotSpec._IOption<BigInteger> _out8;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out6, out _out7, out _out8);
      _7_okPub = _out6;
      _8_errPub = _out7;
      _9_idOpt = _out8;
      WasteMeNotSpec._IAnuncio _10_a;
      _10_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(_0_sys.anuncios,(_9_idOpt).dtor_value);
    }
    public static void Test__Cenario11a__Conflito__RetirarAnuncioComEncomendaAtiva()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Teresa"), WasteMeNotSpec.Papel.create_Comprador(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"));
      bool _1___v24;
      WasteMeNotSpec._IErroAnuncio _2___v25;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(12), out _out0, out _out1);
      _1___v24 = _out0;
      _2___v25 = _out1;
      bool _3___v26;
      WasteMeNotSpec._IErroAnuncio _4___v27;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(120), out _out2, out _out3);
      _3___v26 = _out2;
      _4___v27 = _out3;
      bool _5___v28;
      WasteMeNotSpec._IErroAnuncio _6___v29;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out4, out _out5);
      _5___v28 = _out4;
      _6___v29 = _out5;
      bool _7_okP1;
      WasteMeNotSpec._IErroAnuncio _8___v30;
      WasteMeNotSpec._IOption<BigInteger> _9_id1Opt;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      WasteMeNotSpec._IOption<BigInteger> _out8;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out6, out _out7, out _out8);
      _7_okP1 = _out6;
      _8___v30 = _out7;
      _9_id1Opt = _out8;
      BigInteger _10_id1;
      _10_id1 = (_9_id1Opt).dtor_value;
      BigInteger _11_eid;
      BigInteger _out9;
      _out9 = (_0_sys).CriarEncomendaPendente(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _10_id1, new BigInteger(3), new BigInteger(120));
      _11_eid = _out9;
      bool _12_okRet1;
      WasteMeNotSpec._IErroAnuncio _13_errRet1;
      bool _out10;
      WasteMeNotSpec._IErroAnuncio _out11;
      (_0_sys).RetirarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _10_id1, out _out10, out _out11);
      _12_okRet1 = _out10;
      _13_errRet1 = _out11;
    }
    public static void Test__Cenario11b__RetirarAnuncioSemEncomendas__E__GarantiaMinima()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _1___v31;
      WasteMeNotSpec._IErroAnuncio _2___v32;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(12), out _out0, out _out1);
      _1___v31 = _out0;
      _2___v32 = _out1;
      bool _3___v33;
      WasteMeNotSpec._IErroAnuncio _4___v34;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(120), out _out2, out _out3);
      _3___v33 = _out2;
      _4___v34 = _out3;
      bool _5___v35;
      WasteMeNotSpec._IErroAnuncio _6___v36;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out4, out _out5);
      _5___v35 = _out4;
      _6___v36 = _out5;
      bool _7_okP1;
      WasteMeNotSpec._IErroAnuncio _8___v37;
      WasteMeNotSpec._IOption<BigInteger> _9_id1Opt;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      WasteMeNotSpec._IOption<BigInteger> _out8;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out6, out _out7, out _out8);
      _7_okP1 = _out6;
      _8___v37 = _out7;
      _9_id1Opt = _out8;
      BigInteger _10_id1;
      _10_id1 = (_9_id1Opt).dtor_value;
      bool _11___v38;
      WasteMeNotSpec._IErroAnuncio _12___v39;
      bool _out9;
      WasteMeNotSpec._IErroAnuncio _out10;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("limoes"), new BigInteger(5), out _out9, out _out10);
      _11___v38 = _out9;
      _12___v39 = _out10;
      bool _13___v40;
      WasteMeNotSpec._IErroAnuncio _14___v41;
      bool _out11;
      WasteMeNotSpec._IErroAnuncio _out12;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(100), out _out11, out _out12);
      _13___v40 = _out11;
      _14___v41 = _out12;
      bool _15___v42;
      WasteMeNotSpec._IErroAnuncio _16___v43;
      bool _out13;
      WasteMeNotSpec._IErroAnuncio _out14;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out13, out _out14);
      _15___v42 = _out13;
      _16___v43 = _out14;
      bool _17_okP2;
      WasteMeNotSpec._IErroAnuncio _18___v44;
      WasteMeNotSpec._IOption<BigInteger> _19_id2Opt;
      bool _out15;
      WasteMeNotSpec._IErroAnuncio _out16;
      WasteMeNotSpec._IOption<BigInteger> _out17;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out15, out _out16, out _out17);
      _17_okP2 = _out15;
      _18___v44 = _out16;
      _19_id2Opt = _out17;
      BigInteger _20_id2;
      _20_id2 = (_19_id2Opt).dtor_value;
      bool _21_okRet2;
      WasteMeNotSpec._IErroAnuncio _22_errRet2;
      bool _out18;
      WasteMeNotSpec._IErroAnuncio _out19;
      (_0_sys).RetirarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _20_id2, out _out18, out _out19);
      _21_okRet2 = _out18;
      _22_errRet2 = _out19;
    }
    public static void Test__Cenario12__Negativos__SessaoPapelEExpiracao()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Teresa"), WasteMeNotSpec.Papel.create_Comprador(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"));
      bool _1_okSemSessao;
      WasteMeNotSpec._IErroAnuncio _2_errSemSessao;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(100), out _out0, out _out1);
      _1_okSemSessao = _out0;
      _2_errSemSessao = _out1;
      bool _3_okPapel;
      WasteMeNotSpec._IErroAnuncio _4_errPapel;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), new BigInteger(100), out _out2, out _out3);
      _3_okPapel = _out2;
      _4_errPapel = _out3;
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _5_okDataBad;
      WasteMeNotSpec._IErroAnuncio _6_errDataBad;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(10), out _out4, out _out5);
      _5_okDataBad = _out4;
      _6_errDataBad = _out5;
      bool _7___v45;
      WasteMeNotSpec._IErroAnuncio _8___v46;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("peras"), new BigInteger(7), out _out6, out _out7);
      _7___v45 = _out6;
      _8___v46 = _out7;
      bool _9___v47;
      WasteMeNotSpec._IErroAnuncio _10___v48;
      bool _out8;
      WasteMeNotSpec._IErroAnuncio _out9;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(130), out _out8, out _out9);
      _9___v47 = _out8;
      _10___v48 = _out9;
      bool _11___v49;
      WasteMeNotSpec._IErroAnuncio _12___v50;
      bool _out10;
      WasteMeNotSpec._IErroAnuncio _out11;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(20), out _out10, out _out11);
      _11___v49 = _out10;
      _12___v50 = _out11;
      bool _13_okPub;
      WasteMeNotSpec._IErroAnuncio _14___v51;
      WasteMeNotSpec._IOption<BigInteger> _15_idOpt;
      bool _out12;
      WasteMeNotSpec._IErroAnuncio _out13;
      WasteMeNotSpec._IOption<BigInteger> _out14;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out12, out _out13, out _out14);
      _13_okPub = _out12;
      _14___v51 = _out13;
      _15_idOpt = _out14;
      BigInteger _16_id;
      _16_id = (_15_idOpt).dtor_value;
      (_0_sys).AvancarRelogioEExpirar(new BigInteger(10));
      Dafny.ISequence<BigInteger> _17_visiveis;
      Dafny.ISequence<BigInteger> _out15;
      _out15 = (_0_sys).ListarAnunciosVisiveis();
      _17_visiveis = _out15;
    }
    public static void Test__Cenario13__Seguranca__AutorizacaoProdutoVazioESessao()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      _0_sys = _nw0;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("manuel"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Manuel"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta da Serra"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("manuel"));
      bool _1_okVazio;
      WasteMeNotSpec._IErroAnuncio _2_errVazio;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), new BigInteger(5), out _out0, out _out1);
      _1_okVazio = _out0;
      _2_errVazio = _out1;
      bool _3___v52;
      WasteMeNotSpec._IErroAnuncio _4___v53;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (_0_sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(8), out _out2, out _out3);
      _3___v52 = _out2;
      _4___v53 = _out3;
      bool _5___v54;
      WasteMeNotSpec._IErroAnuncio _6___v55;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(100), out _out4, out _out5);
      _5___v54 = _out4;
      _6___v55 = _out5;
      bool _7___v56;
      WasteMeNotSpec._IErroAnuncio _8___v57;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      (_0_sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out6, out _out7);
      _7___v56 = _out6;
      _8___v57 = _out7;
      bool _9_okPub;
      WasteMeNotSpec._IErroAnuncio _10___v58;
      WasteMeNotSpec._IOption<BigInteger> _11_idOpt;
      bool _out8;
      WasteMeNotSpec._IErroAnuncio _out9;
      WasteMeNotSpec._IOption<BigInteger> _out10;
      (_0_sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out8, out _out9, out _out10);
      _9_okPub = _out8;
      _10___v58 = _out9;
      _11_idOpt = _out10;
      BigInteger _12_id;
      _12_id = (_11_idOpt).dtor_value;
      bool _13_okAlheio;
      WasteMeNotSpec._IErroAnuncio _14_errAlheio;
      bool _out11;
      WasteMeNotSpec._IErroAnuncio _out12;
      (_0_sys).RetirarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("manuel"), _12_id, out _out11, out _out12);
      _13_okAlheio = _out11;
      _14_errAlheio = _out12;
      (_0_sys).TerminarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      bool _15_okPosLogout;
      WasteMeNotSpec._IErroAnuncio _16_errPosLogout;
      bool _out13;
      WasteMeNotSpec._IErroAnuncio _out14;
      (_0_sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(90), out _out13, out _out14);
      _15_okPosLogout = _out13;
      _16_errPosLogout = _out14;
    }
    public static void PrepararContextoUC15(out WasteMeNotSpec.WasteMeNot sys, out BigInteger aid)
    {
      sys = default(WasteMeNotSpec.WasteMeNot);
      aid = BigInteger.Zero;
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      sys = _nw0;
      (sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Teresa"), WasteMeNotSpec.Papel.create_Comprador(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""));
      (sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      (sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"));
      bool _0___v59;
      WasteMeNotSpec._IErroAnuncio _1___v60;
      bool _out0;
      WasteMeNotSpec._IErroAnuncio _out1;
      (sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(12), out _out0, out _out1);
      _0___v59 = _out0;
      _1___v60 = _out1;
      bool _2___v61;
      WasteMeNotSpec._IErroAnuncio _3___v62;
      bool _out2;
      WasteMeNotSpec._IErroAnuncio _out3;
      (sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(120), out _out2, out _out3);
      _2___v61 = _out2;
      _3___v62 = _out3;
      bool _4___v63;
      WasteMeNotSpec._IErroAnuncio _5___v64;
      bool _out4;
      WasteMeNotSpec._IErroAnuncio _out5;
      (sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out4, out _out5);
      _4___v63 = _out4;
      _5___v64 = _out5;
      bool _6_ok;
      WasteMeNotSpec._IErroAnuncio _7___v65;
      WasteMeNotSpec._IOption<BigInteger> _8_aidOpt;
      bool _out6;
      WasteMeNotSpec._IErroAnuncio _out7;
      WasteMeNotSpec._IOption<BigInteger> _out8;
      (sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out6, out _out7, out _out8);
      _6_ok = _out6;
      _7___v65 = _out7;
      _8_aidOpt = _out8;
      aid = (_8_aidOpt).dtor_value;
    }
    public static void PrepararNegociacaoAceiteUC15(out WasteMeNotSpec.WasteMeNot sys, out BigInteger nid)
    {
      sys = default(WasteMeNotSpec.WasteMeNot);
      nid = BigInteger.Zero;
      BigInteger _0_aid = BigInteger.Zero;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC15(out _out0, out _out1);
      sys = _out0;
      _0_aid = _out1;
      bool _1_okP;
      WasteMeNotSpec._IErroNegociacao _2_errP;
      WasteMeNotSpec._IOption<BigInteger> _3_nidOpt;
      bool _out2;
      WasteMeNotSpec._IErroNegociacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (sys).ProporPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _0_aid, new BigInteger(100), out _out2, out _out3, out _out4);
      _1_okP = _out2;
      _2_errP = _out3;
      _3_nidOpt = _out4;
      nid = (_3_nidOpt).dtor_value;
      bool _4_okC;
      WasteMeNotSpec._IErroNegociacao _5_errC;
      bool _out5;
      WasteMeNotSpec._IErroNegociacao _out6;
      (sys).EnviarContraproposta(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), nid, new BigInteger(110), out _out5, out _out6);
      _4_okC = _out5;
      _5_errC = _out6;
      bool _6_okA;
      WasteMeNotSpec._IErroNegociacao _7_errA;
      bool _out7;
      WasteMeNotSpec._IErroNegociacao _out8;
      (sys).AceitarProposta(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), nid, out _out7, out _out8);
      _6_okA = _out7;
      _7_errA = _out8;
    }
    public static void Test__UC15__FluxoPrincipal__AceitarContrapropostaEEncomendar()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_nid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararNegociacaoAceiteUC15(out _out0, out _out1);
      _0_sys = _out0;
      _1_nid = _out1;
      bool _2_okE;
      WasteMeNotSpec._IErroNegociacao _3_errE;
      WasteMeNotSpec._IOption<BigInteger> _4_eidOpt;
      WasteMeNotSpec._IOption<BigInteger> _5_agreedPriceOpt;
      bool _out2;
      WasteMeNotSpec._IErroNegociacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      WasteMeNotSpec._IOption<BigInteger> _out5;
      (_0_sys).CriarEncomendaNegociada(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_nid, new BigInteger(2), out _out2, out _out3, out _out4, out _out5);
      _2_okE = _out2;
      _3_errE = _out3;
      _4_eidOpt = _out4;
      _5_agreedPriceOpt = _out5;
      BigInteger _6_eid;
      _6_eid = (_4_eidOpt).dtor_value;
    }
    public static void Test__UC15__EncomendaNegociadaDuplicadaNaoAlteraEstado()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_nid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararNegociacaoAceiteUC15(out _out0, out _out1);
      _0_sys = _out0;
      _1_nid = _out1;
      bool _2_okE;
      WasteMeNotSpec._IErroNegociacao _3___v66;
      WasteMeNotSpec._IOption<BigInteger> _4_eidOpt;
      WasteMeNotSpec._IOption<BigInteger> _5___v67;
      bool _out2;
      WasteMeNotSpec._IErroNegociacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      WasteMeNotSpec._IOption<BigInteger> _out5;
      (_0_sys).CriarEncomendaNegociada(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_nid, new BigInteger(2), out _out2, out _out3, out _out4, out _out5);
      _2_okE = _out2;
      _3___v66 = _out3;
      _4_eidOpt = _out4;
      _5___v67 = _out5;
      Dafny.IMap<BigInteger,WasteMeNotSpec._IEncomenda> _6_oldEncomendas;
      _6_oldEncomendas = _0_sys.encomendas;
      BigInteger _7_aid;
      _7_aid = (Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(_0_sys.negociacoes,_1_nid)).dtor_anuncioId;
      BigInteger _8_oldStock;
      _8_oldStock = (Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(_0_sys.anuncios,_7_aid)).dtor_qtdDisponivelKg;
      bool _9_okDup;
      WasteMeNotSpec._IErroNegociacao _10_errDup;
      WasteMeNotSpec._IOption<BigInteger> _11_dupEid;
      WasteMeNotSpec._IOption<BigInteger> _12_dupPrice;
      bool _out6;
      WasteMeNotSpec._IErroNegociacao _out7;
      WasteMeNotSpec._IOption<BigInteger> _out8;
      WasteMeNotSpec._IOption<BigInteger> _out9;
      (_0_sys).CriarEncomendaNegociada(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_nid, BigInteger.One, out _out6, out _out7, out _out8, out _out9);
      _9_okDup = _out6;
      _10_errDup = _out7;
      _11_dupEid = _out8;
      _12_dupPrice = _out9;
    }
    public static void Test__UC15__ContrapropostaDoComprador()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_aid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC15(out _out0, out _out1);
      _0_sys = _out0;
      _1_aid = _out1;
      bool _2___v68;
      WasteMeNotSpec._IErroNegociacao _3___v69;
      WasteMeNotSpec._IOption<BigInteger> _4_nidOpt;
      bool _out2;
      WasteMeNotSpec._IErroNegociacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).ProporPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_aid, new BigInteger(100), out _out2, out _out3, out _out4);
      _2___v68 = _out2;
      _3___v69 = _out3;
      _4_nidOpt = _out4;
      BigInteger _5_nid;
      _5_nid = (_4_nidOpt).dtor_value;
      bool _6_okP;
      WasteMeNotSpec._IErroNegociacao _7_errP;
      bool _out5;
      WasteMeNotSpec._IErroNegociacao _out6;
      (_0_sys).EnviarContraproposta(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _5_nid, new BigInteger(110), out _out5, out _out6);
      _6_okP = _out5;
      _7_errP = _out6;
      bool _8_okC;
      WasteMeNotSpec._IErroNegociacao _9_errC;
      bool _out7;
      WasteMeNotSpec._IErroNegociacao _out8;
      (_0_sys).EnviarContraproposta(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _5_nid, new BigInteger(105), out _out7, out _out8);
      _8_okC = _out7;
      _9_errC = _out8;
      bool _10_okA;
      WasteMeNotSpec._IErroNegociacao _11_errA;
      bool _out9;
      WasteMeNotSpec._IErroNegociacao _out10;
      (_0_sys).AceitarProposta(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _5_nid, out _out9, out _out10);
      _10_okA = _out9;
      _11_errA = _out10;
    }
    public static void Test__UC15__RejeitarMantemEncomendaAoPrecoListado()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_aid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC15(out _out0, out _out1);
      _0_sys = _out0;
      _1_aid = _out1;
      bool _2___v70;
      WasteMeNotSpec._IErroNegociacao _3___v71;
      WasteMeNotSpec._IOption<BigInteger> _4_nidOpt;
      bool _out2;
      WasteMeNotSpec._IErroNegociacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).ProporPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_aid, new BigInteger(100), out _out2, out _out3, out _out4);
      _2___v70 = _out2;
      _3___v71 = _out3;
      _4_nidOpt = _out4;
      bool _5_okR;
      WasteMeNotSpec._IErroNegociacao _6_errR;
      bool _out5;
      WasteMeNotSpec._IErroNegociacao _out6;
      (_0_sys).RejeitarProposta(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), (_4_nidOpt).dtor_value, out _out5, out _out6);
      _5_okR = _out5;
      _6_errR = _out6;
      BigInteger _7_eid;
      BigInteger _out7;
      _out7 = (_0_sys).CriarEncomendaPendente(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_aid, BigInteger.One, new BigInteger(120));
      _7_eid = _out7;
    }
    public static void Test__UC15__DesistenciaDoComprador()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_aid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC15(out _out0, out _out1);
      _0_sys = _out0;
      _1_aid = _out1;
      bool _2___v72;
      WasteMeNotSpec._IErroNegociacao _3___v73;
      WasteMeNotSpec._IOption<BigInteger> _4_nidOpt;
      bool _out2;
      WasteMeNotSpec._IErroNegociacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).ProporPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_aid, new BigInteger(100), out _out2, out _out3, out _out4);
      _2___v72 = _out2;
      _3___v73 = _out3;
      _4_nidOpt = _out4;
      BigInteger _5_nid;
      _5_nid = (_4_nidOpt).dtor_value;
      bool _6_okC;
      WasteMeNotSpec._IErroNegociacao _7_errC;
      bool _out5;
      WasteMeNotSpec._IErroNegociacao _out6;
      (_0_sys).EnviarContraproposta(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _5_nid, new BigInteger(110), out _out5, out _out6);
      _6_okC = _out5;
      _7_errC = _out6;
      bool _8_okR;
      WasteMeNotSpec._IErroNegociacao _9_errR;
      bool _out7;
      WasteMeNotSpec._IErroNegociacao _out8;
      (_0_sys).RetirarProposta(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _5_nid, out _out7, out _out8);
      _8_okR = _out7;
      _9_errR = _out8;
    }
    public static void Test__UC15__ValidacaoDePrecoTurnoESessao()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_aid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC15(out _out0, out _out1);
      _0_sys = _out0;
      _1_aid = _out1;
      BigInteger _2_proximaIdInicial;
      _2_proximaIdInicial = _0_sys.proximaNegociacaoId;
      bool _3_okNeg;
      WasteMeNotSpec._IErroNegociacao _4_errNeg;
      WasteMeNotSpec._IOption<BigInteger> _5___v74;
      bool _out2;
      WasteMeNotSpec._IErroNegociacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).ProporPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_aid, new BigInteger(-1), out _out2, out _out3, out _out4);
      _3_okNeg = _out2;
      _4_errNeg = _out3;
      _5___v74 = _out4;
      bool _6_okSame;
      WasteMeNotSpec._IErroNegociacao _7_errSame;
      WasteMeNotSpec._IOption<BigInteger> _8___v75;
      bool _out5;
      WasteMeNotSpec._IErroNegociacao _out6;
      WasteMeNotSpec._IOption<BigInteger> _out7;
      (_0_sys).ProporPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_aid, new BigInteger(120), out _out5, out _out6, out _out7);
      _6_okSame = _out5;
      _7_errSame = _out6;
      _8___v75 = _out7;
      bool _9_okP;
      WasteMeNotSpec._IErroNegociacao _10___v76;
      WasteMeNotSpec._IOption<BigInteger> _11_nidOpt;
      bool _out8;
      WasteMeNotSpec._IErroNegociacao _out9;
      WasteMeNotSpec._IOption<BigInteger> _out10;
      (_0_sys).ProporPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_aid, new BigInteger(100), out _out8, out _out9, out _out10);
      _9_okP = _out8;
      _10___v76 = _out9;
      _11_nidOpt = _out10;
      BigInteger _12_nid;
      _12_nid = (_11_nidOpt).dtor_value;
      bool _13_okDup;
      WasteMeNotSpec._IErroNegociacao _14_errDup;
      WasteMeNotSpec._IOption<BigInteger> _15___v77;
      bool _out11;
      WasteMeNotSpec._IErroNegociacao _out12;
      WasteMeNotSpec._IOption<BigInteger> _out13;
      (_0_sys).ProporPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_aid, new BigInteger(90), out _out11, out _out12, out _out13);
      _13_okDup = _out11;
      _14_errDup = _out12;
      _15___v77 = _out13;
      bool _16_okTurn;
      WasteMeNotSpec._IErroNegociacao _17_errTurn;
      bool _out14;
      WasteMeNotSpec._IErroNegociacao _out15;
      (_0_sys).EnviarContraproposta(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _12_nid, new BigInteger(95), out _out14, out _out15);
      _16_okTurn = _out14;
      _17_errTurn = _out15;
      (_0_sys).TerminarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"));
      bool _18_okSession;
      WasteMeNotSpec._IErroNegociacao _19_errSession;
      WasteMeNotSpec._IOption<BigInteger> _20___v78;
      bool _out16;
      WasteMeNotSpec._IErroNegociacao _out17;
      WasteMeNotSpec._IOption<BigInteger> _out18;
      (_0_sys).ProporPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_aid, new BigInteger(90), out _out16, out _out17, out _out18);
      _18_okSession = _out16;
      _19_errSession = _out17;
      _20___v78 = _out18;
    }
    public static WasteMeNotSpec.WasteMeNot PrepararUtilizadoresUC10()
    {
      WasteMeNotSpec.WasteMeNot sys = default(WasteMeNotSpec.WasteMeNot);
      WasteMeNotSpec.WasteMeNot _nw0 = new WasteMeNotSpec.WasteMeNot();
      _nw0.__ctor(new BigInteger(10));
      sys = _nw0;
      (sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Antonio"), WasteMeNotSpec.Papel.create_Produtor(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quinta do Vale"));
      (sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Teresa"), WasteMeNotSpec.Papel.create_Comprador(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""));
      (sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rui"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Rui"), WasteMeNotSpec.Papel.create_Transporte(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""));
      (sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
      (sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"));
      (sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rui"));
      return sys;
    }
    public static void PrepararContextoUC10(bool entregue, out WasteMeNotSpec.WasteMeNot sys, out BigInteger eid)
    {
      sys = default(WasteMeNotSpec.WasteMeNot);
      eid = BigInteger.Zero;
      WasteMeNotSpec.WasteMeNot _out0;
      _out0 = WasteMeNotSpec.__default.PrepararUtilizadoresUC10();
      sys = _out0;
      bool _0___v79;
      WasteMeNotSpec._IErroAnuncio _1___v80;
      bool _out1;
      WasteMeNotSpec._IErroAnuncio _out2;
      (sys).ConfirmarOuCorrigirProdutoEQuantidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("laranjas"), new BigInteger(12), out _out1, out _out2);
      _0___v79 = _out1;
      _1___v80 = _out2;
      bool _2___v81;
      WasteMeNotSpec._IErroAnuncio _3___v82;
      bool _out3;
      WasteMeNotSpec._IErroAnuncio _out4;
      (sys).DefinirPreco(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), new BigInteger(120), out _out3, out _out4);
      _2___v81 = _out3;
      _3___v82 = _out4;
      bool _4___v83;
      WasteMeNotSpec._IErroAnuncio _5___v84;
      bool _out5;
      WasteMeNotSpec._IErroAnuncio _out6;
      (sys).DefinirRecolhaEValidade(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), WasteMeNotSpec.ModoRecolha.create_NaQuinta(), false, BigInteger.Zero, new BigInteger(34), out _out5, out _out6);
      _4___v83 = _out5;
      _5___v84 = _out6;
      bool _6_okP;
      WasteMeNotSpec._IErroAnuncio _7___v85;
      WasteMeNotSpec._IOption<BigInteger> _8_idOpt;
      bool _out7;
      WasteMeNotSpec._IErroAnuncio _out8;
      WasteMeNotSpec._IOption<BigInteger> _out9;
      (sys).PublicarAnuncio(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), true, out _out7, out _out8, out _out9);
      _6_okP = _out7;
      _7___v85 = _out8;
      _8_idOpt = _out9;
      BigInteger _out10;
      _out10 = (sys).CriarEncomendaPendente(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), (_8_idOpt).dtor_value, new BigInteger(3), new BigInteger(120));
      eid = _out10;
      (sys).AtribuirTransportador(eid, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rui"));
      (sys).MarcarEncomendaConfirmada(eid);
      if (entregue) {
        (sys).MarcarEncomendaEntregue(eid);
      }
    }
    public static void Test__UC10__Cenario1__FluxoPrincipal__AvaliarProdutor()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_eid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC10(true, out _out0, out _out1);
      _0_sys = _out0;
      _1_eid = _out1;
      bool _2_ok;
      WasteMeNotSpec._IErroAvaliacao _3_erro;
      WasteMeNotSpec._IOption<BigInteger> _4_avid;
      bool _out2;
      WasteMeNotSpec._IErroAvaliacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Fruta fresca e entrega pontual"), out _out2, out _out3, out _out4);
      _2_ok = _out2;
      _3_erro = _out3;
      _4_avid = _out4;
      WasteMeNotSpec._IAvaliacao _5_av;
      _5_av = Dafny.Map<BigInteger, WasteMeNotSpec._IAvaliacao>.Select(_0_sys.avaliacoes,(_4_avid).dtor_value);
    }
    public static void Test__UC10__Cenario2__Alternativa__AvaliarTransportador()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_eid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC10(true, out _out0, out _out1);
      _0_sys = _out0;
      _1_eid = _out1;
      bool _2_ok1;
      WasteMeNotSpec._IErroAvaliacao _3___v86;
      WasteMeNotSpec._IOption<BigInteger> _4_avid1;
      bool _out2;
      WasteMeNotSpec._IErroAvaliacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Fruta fresca"), out _out2, out _out3, out _out4);
      _2_ok1 = _out2;
      _3___v86 = _out3;
      _4_avid1 = _out4;
      bool _5_ok2;
      WasteMeNotSpec._IErroAvaliacao _6_erro2;
      WasteMeNotSpec._IOption<BigInteger> _7_avid2;
      bool _out5;
      WasteMeNotSpec._IErroAvaliacao _out6;
      WasteMeNotSpec._IOption<BigInteger> _out7;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rui"), _1_eid, new BigInteger(4), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out5, out _out6, out _out7);
      _5_ok2 = _out5;
      _6_erro2 = _out6;
      _7_avid2 = _out7;
    }
    public static void Test__UC10__Cenario3__Alternativa__ProdutorAvaliaComprador()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_eid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC10(true, out _out0, out _out1);
      _0_sys = _out0;
      _1_eid = _out1;
      bool _2_ok;
      WasteMeNotSpec._IErroAvaliacao _3_erro;
      WasteMeNotSpec._IOption<BigInteger> _4_avid;
      bool _out2;
      WasteMeNotSpec._IErroAvaliacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out2, out _out3, out _out4);
      _2_ok = _out2;
      _3_erro = _out3;
      _4_avid = _out4;
    }
    public static void Test__UC10__Cenario5__Excecao__DesistirAntesDeSubmeter()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_eid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC10(true, out _out0, out _out1);
      _0_sys = _out0;
      _1_eid = _out1;
    }
    public static void Test__UC10__Cenario6__Excecao__EncomendaNaoEntregue()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_eid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC10(false, out _out0, out _out1);
      _0_sys = _out0;
      _1_eid = _out1;
      bool _2_ok;
      WasteMeNotSpec._IErroAvaliacao _3_erro;
      WasteMeNotSpec._IOption<BigInteger> _4_avid;
      bool _out2;
      WasteMeNotSpec._IErroAvaliacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out2, out _out3, out _out4);
      _2_ok = _out2;
      _3_erro = _out3;
      _4_avid = _out4;
      (_0_sys).MarcarEncomendaEntregue(_1_eid);
      bool _5_ok2;
      WasteMeNotSpec._IErroAvaliacao _6_erro2;
      WasteMeNotSpec._IOption<BigInteger> _7___v87;
      bool _out5;
      WasteMeNotSpec._IErroAvaliacao _out6;
      WasteMeNotSpec._IOption<BigInteger> _out7;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out5, out _out6, out _out7);
      _5_ok2 = _out5;
      _6_erro2 = _out6;
      _7___v87 = _out7;
    }
    public static void Test__UC10__Cenario7__Excecao__AvaliacaoSemNotaValida()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_eid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC10(true, out _out0, out _out1);
      _0_sys = _out0;
      _1_eid = _out1;
      bool _2_ok0;
      WasteMeNotSpec._IErroAvaliacao _3_erro0;
      WasteMeNotSpec._IOption<BigInteger> _4___v88;
      bool _out2;
      WasteMeNotSpec._IErroAvaliacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, BigInteger.Zero, Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out2, out _out3, out _out4);
      _2_ok0 = _out2;
      _3_erro0 = _out3;
      _4___v88 = _out4;
      bool _5_ok6;
      WasteMeNotSpec._IErroAvaliacao _6_erro6;
      WasteMeNotSpec._IOption<BigInteger> _7___v89;
      bool _out5;
      WasteMeNotSpec._IErroAvaliacao _out6;
      WasteMeNotSpec._IOption<BigInteger> _out7;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(6), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out5, out _out6, out _out7);
      _5_ok6 = _out5;
      _6_erro6 = _out6;
      _7___v89 = _out7;
      bool _8_ok1;
      WasteMeNotSpec._IErroAvaliacao _9_erro1;
      WasteMeNotSpec._IOption<BigInteger> _10___v90;
      bool _out8;
      WasteMeNotSpec._IErroAvaliacao _out9;
      WasteMeNotSpec._IOption<BigInteger> _out10;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, BigInteger.One, Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out8, out _out9, out _out10);
      _8_ok1 = _out8;
      _9_erro1 = _out9;
      _10___v90 = _out10;
    }
    public static void Test__UC10__Cenario8__Negativos__AutoDuplicadoNaoParticipanteSemSessao()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_eid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC10(true, out _out0, out _out1);
      _0_sys = _out0;
      _1_eid = _out1;
      bool _2_okA;
      WasteMeNotSpec._IErroAvaliacao _3_erroA;
      WasteMeNotSpec._IOption<BigInteger> _4___v91;
      bool _out2;
      WasteMeNotSpec._IErroAvaliacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out2, out _out3, out _out4);
      _2_okA = _out2;
      _3_erroA = _out3;
      _4___v91 = _out4;
      (_0_sys).RegistarUtilizador(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("joao"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Joao"), WasteMeNotSpec.Papel.create_Comprador(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""));
      (_0_sys).IniciarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("joao"));
      bool _5_okN;
      WasteMeNotSpec._IErroAvaliacao _6_erroN;
      WasteMeNotSpec._IOption<BigInteger> _7___v92;
      bool _out5;
      WasteMeNotSpec._IErroAvaliacao _out6;
      WasteMeNotSpec._IOption<BigInteger> _out7;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("joao"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out5, out _out6, out _out7);
      _5_okN = _out5;
      _6_erroN = _out6;
      _7___v92 = _out7;
      bool _8_okN2;
      WasteMeNotSpec._IErroAvaliacao _9_erroN2;
      WasteMeNotSpec._IOption<BigInteger> _10___v93;
      bool _out8;
      WasteMeNotSpec._IErroAvaliacao _out9;
      WasteMeNotSpec._IOption<BigInteger> _out10;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("joao"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out8, out _out9, out _out10);
      _8_okN2 = _out8;
      _9_erroN2 = _out9;
      _10___v93 = _out10;
      bool _11_okD1;
      WasteMeNotSpec._IErroAvaliacao _12___v94;
      WasteMeNotSpec._IOption<BigInteger> _13_avD1;
      bool _out11;
      WasteMeNotSpec._IErroAvaliacao _out12;
      WasteMeNotSpec._IOption<BigInteger> _out13;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out11, out _out12, out _out13);
      _11_okD1 = _out11;
      _12___v94 = _out12;
      _13_avD1 = _out13;
      bool _14_okD2;
      WasteMeNotSpec._IErroAvaliacao _15_erroD2;
      WasteMeNotSpec._IOption<BigInteger> _16___v95;
      bool _out14;
      WasteMeNotSpec._IErroAvaliacao _out15;
      WasteMeNotSpec._IOption<BigInteger> _out16;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, BigInteger.One, Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out14, out _out15, out _out16);
      _14_okD2 = _out14;
      _15_erroD2 = _out15;
      _16___v95 = _out16;
      (_0_sys).TerminarSessao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rui"));
      bool _17_okS;
      WasteMeNotSpec._IErroAvaliacao _18_erroS;
      WasteMeNotSpec._IOption<BigInteger> _19___v96;
      bool _out17;
      WasteMeNotSpec._IErroAvaliacao _out18;
      WasteMeNotSpec._IOption<BigInteger> _out19;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rui"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(4), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out17, out _out18, out _out19);
      _17_okS = _out17;
      _18_erroS = _out18;
      _19___v96 = _out19;
    }
    public static void Test__UC10__Cenario9__MediaCoerenteComVariasAvaliacoes()
    {
      WasteMeNotSpec.WasteMeNot _0_sys;
      BigInteger _1_eid;
      WasteMeNotSpec.WasteMeNot _out0;
      BigInteger _out1;
      WasteMeNotSpec.__default.PrepararContextoUC10(true, out _out0, out _out1);
      _0_sys = _out0;
      _1_eid = _out1;
      bool _2_ok1;
      WasteMeNotSpec._IErroAvaliacao _3___v97;
      WasteMeNotSpec._IOption<BigInteger> _4___v98;
      bool _out2;
      WasteMeNotSpec._IErroAvaliacao _out3;
      WasteMeNotSpec._IOption<BigInteger> _out4;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("teresa"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(5), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out2, out _out3, out _out4);
      _2_ok1 = _out2;
      _3___v97 = _out3;
      _4___v98 = _out4;
      bool _5_ok2;
      WasteMeNotSpec._IErroAvaliacao _6___v99;
      WasteMeNotSpec._IOption<BigInteger> _7___v100;
      bool _out5;
      WasteMeNotSpec._IErroAvaliacao _out6;
      WasteMeNotSpec._IOption<BigInteger> _out7;
      (_0_sys).RegistarAvaliacao(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rui"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"), _1_eid, new BigInteger(3), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), out _out5, out _out6, out _out7);
      _5_ok2 = _out5;
      _6___v99 = _out6;
      _7___v100 = _out7;
      WasteMeNotSpec._IUtilizador _8_u;
      _8_u = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(_0_sys.utilizadores,Dafny.Sequence<Dafny.Rune>.UnicodeFromString("antonio"));
    }
    public static void _Main(Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> __noArgsParameter)
    {
      WasteMeNotSpec.__default.Test__Cenario1__FluxoPrincipal__PublicarComFotografia();
      WasteMeNotSpec.__default.Test__Cenario2__Alternativo__CorrigirProdutoSugerido();
      WasteMeNotSpec.__default.Test__Cenario3__Excecao__FotografiaSemUtilidade();
      WasteMeNotSpec.__default.Test__Cenario4__Excecao__QuantidadeInvalida();
      WasteMeNotSpec.__default.Test__Cenario5__Excecao__PrecoInvalido();
      WasteMeNotSpec.__default.Test__Cenario6__Alternativo__OferecerProdutoGratuito();
      WasteMeNotSpec.__default.Test__Cenario7__Excecao__PublicarSemRedeESincronizar();
      WasteMeNotSpec.__default.Test__Cenario8__Conflito__OfflineExpiradoDescartado();
      WasteMeNotSpec.__default.Test__Cenario9__PontoDeEncontroEEntregaComTaxa();
      WasteMeNotSpec.__default.Test__Cenario10__OrdemAlternativaPassosWhen();
      WasteMeNotSpec.__default.Test__Cenario11a__Conflito__RetirarAnuncioComEncomendaAtiva();
      WasteMeNotSpec.__default.Test__Cenario11b__RetirarAnuncioSemEncomendas__E__GarantiaMinima();
      WasteMeNotSpec.__default.Test__Cenario12__Negativos__SessaoPapelEExpiracao();
      WasteMeNotSpec.__default.Test__Cenario13__Seguranca__AutorizacaoProdutoVazioESessao();
      WasteMeNotSpec.__default.Test__UC10__Cenario1__FluxoPrincipal__AvaliarProdutor();
      WasteMeNotSpec.__default.Test__UC10__Cenario2__Alternativa__AvaliarTransportador();
      WasteMeNotSpec.__default.Test__UC10__Cenario3__Alternativa__ProdutorAvaliaComprador();
      WasteMeNotSpec.__default.Test__UC10__Cenario5__Excecao__DesistirAntesDeSubmeter();
      WasteMeNotSpec.__default.Test__UC10__Cenario6__Excecao__EncomendaNaoEntregue();
      WasteMeNotSpec.__default.Test__UC10__Cenario7__Excecao__AvaliacaoSemNotaValida();
      WasteMeNotSpec.__default.Test__UC10__Cenario8__Negativos__AutoDuplicadoNaoParticipanteSemSessao();
      WasteMeNotSpec.__default.Test__UC10__Cenario9__MediaCoerenteComVariasAvaliacoes();
      WasteMeNotSpec.__default.Test__UC15__FluxoPrincipal__AceitarContrapropostaEEncomendar();
      WasteMeNotSpec.__default.Test__UC15__EncomendaNegociadaDuplicadaNaoAlteraEstado();
      WasteMeNotSpec.__default.Test__UC15__ContrapropostaDoComprador();
      WasteMeNotSpec.__default.Test__UC15__RejeitarMantemEncomendaAoPrecoListado();
      WasteMeNotSpec.__default.Test__UC15__DesistenciaDoComprador();
      WasteMeNotSpec.__default.Test__UC15__ValidacaoDePrecoTurnoESessao();
      Dafny.Helpers.Print((Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Waste me Not (UC15 Negociar preco): todos os cenarios BDD executados e verificados!\n")).ToVerbatimString(false));
      Dafny.Helpers.Print((Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Waste me Not (UC10 Avaliar): todos os cenarios BDD de UC10 executados e verificados!\n")).ToVerbatimString(false));
      Dafny.Helpers.Print((Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Waste me Not (UC01 Criar Anuncio): todos os 14 cenarios BDD executados e verificados com sucesso!\n")).ToVerbatimString(false));
    }
  }

  public interface _IOption<T> {
    bool is_None { get; }
    bool is_Some { get; }
    T dtor_value { get; }
    _IOption<__T> DowncastClone<__T>(Func<T, __T> converter0);
  }
  public abstract class Option<T> : _IOption<T> {
    public Option() {
    }
    public static WasteMeNotSpec._IOption<T> Default() {
      return create_None();
    }
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IOption<T>> _TypeDescriptor() {
      return new Dafny.TypeDescriptor<WasteMeNotSpec._IOption<T>>(WasteMeNotSpec.Option<T>.Default());
    }
    public static _IOption<T> create_None() {
      return new Option_None<T>();
    }
    public static _IOption<T> create_Some(T @value) {
      return new Option_Some<T>(@value);
    }
    public bool is_None { get { return this is Option_None<T>; } }
    public bool is_Some { get { return this is Option_Some<T>; } }
    public T dtor_value {
      get {
        var d = this;
        return ((Option_Some<T>)d)._value;
      }
    }
    public abstract _IOption<__T> DowncastClone<__T>(Func<T, __T> converter0);
  }
  public class Option_None<T> : Option<T> {
    public Option_None() : base() {
    }
    public override _IOption<__T> DowncastClone<__T>(Func<T, __T> converter0) {
      if (this is _IOption<__T> dt) { return dt; }
      return new Option_None<__T>();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Option_None<T>;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Option.None";
      return s;
    }
  }
  public class Option_Some<T> : Option<T> {
    public readonly T _value;
    public Option_Some(T @value) : base() {
      this._value = @value;
    }
    public override _IOption<__T> DowncastClone<__T>(Func<T, __T> converter0) {
      if (this is _IOption<__T> dt) { return dt; }
      return new Option_Some<__T>(converter0(_value));
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Option_Some<T>;
      return oth != null && object.Equals(this._value, oth._value);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._value));
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Option.Some";
      s += "(";
      s += Dafny.Helpers.ToString(this._value);
      s += ")";
      return s;
    }
  }

  public interface _IPapel {
    bool is_Produtor { get; }
    bool is_Comprador { get; }
    bool is_Transporte { get; }
    _IPapel DowncastClone();
  }
  public abstract class Papel : _IPapel {
    public Papel() {
    }
    private static readonly WasteMeNotSpec._IPapel theDefault = create_Produtor();
    public static WasteMeNotSpec._IPapel Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IPapel> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IPapel>(WasteMeNotSpec.Papel.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IPapel> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IPapel create_Produtor() {
      return new Papel_Produtor();
    }
    public static _IPapel create_Comprador() {
      return new Papel_Comprador();
    }
    public static _IPapel create_Transporte() {
      return new Papel_Transporte();
    }
    public bool is_Produtor { get { return this is Papel_Produtor; } }
    public bool is_Comprador { get { return this is Papel_Comprador; } }
    public bool is_Transporte { get { return this is Papel_Transporte; } }
    public static System.Collections.Generic.IEnumerable<_IPapel> AllSingletonConstructors {
      get {
        yield return Papel.create_Produtor();
        yield return Papel.create_Comprador();
        yield return Papel.create_Transporte();
      }
    }
    public abstract _IPapel DowncastClone();
  }
  public class Papel_Produtor : Papel {
    public Papel_Produtor() : base() {
    }
    public override _IPapel DowncastClone() {
      if (this is _IPapel dt) { return dt; }
      return new Papel_Produtor();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Papel_Produtor;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Papel.Produtor";
      return s;
    }
  }
  public class Papel_Comprador : Papel {
    public Papel_Comprador() : base() {
    }
    public override _IPapel DowncastClone() {
      if (this is _IPapel dt) { return dt; }
      return new Papel_Comprador();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Papel_Comprador;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Papel.Comprador";
      return s;
    }
  }
  public class Papel_Transporte : Papel {
    public Papel_Transporte() : base() {
    }
    public override _IPapel DowncastClone() {
      if (this is _IPapel dt) { return dt; }
      return new Papel_Transporte();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Papel_Transporte;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Papel.Transporte";
      return s;
    }
  }

  public interface _IEstadoConta {
    bool is_Ativa { get; }
    bool is_Suspensa { get; }
    _IEstadoConta DowncastClone();
  }
  public abstract class EstadoConta : _IEstadoConta {
    public EstadoConta() {
    }
    private static readonly WasteMeNotSpec._IEstadoConta theDefault = create_Ativa();
    public static WasteMeNotSpec._IEstadoConta Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoConta> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoConta>(WasteMeNotSpec.EstadoConta.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoConta> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IEstadoConta create_Ativa() {
      return new EstadoConta_Ativa();
    }
    public static _IEstadoConta create_Suspensa() {
      return new EstadoConta_Suspensa();
    }
    public bool is_Ativa { get { return this is EstadoConta_Ativa; } }
    public bool is_Suspensa { get { return this is EstadoConta_Suspensa; } }
    public static System.Collections.Generic.IEnumerable<_IEstadoConta> AllSingletonConstructors {
      get {
        yield return EstadoConta.create_Ativa();
        yield return EstadoConta.create_Suspensa();
      }
    }
    public abstract _IEstadoConta DowncastClone();
  }
  public class EstadoConta_Ativa : EstadoConta {
    public EstadoConta_Ativa() : base() {
    }
    public override _IEstadoConta DowncastClone() {
      if (this is _IEstadoConta dt) { return dt; }
      return new EstadoConta_Ativa();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoConta_Ativa;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoConta.Ativa";
      return s;
    }
  }
  public class EstadoConta_Suspensa : EstadoConta {
    public EstadoConta_Suspensa() : base() {
    }
    public override _IEstadoConta DowncastClone() {
      if (this is _IEstadoConta dt) { return dt; }
      return new EstadoConta_Suspensa();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoConta_Suspensa;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoConta.Suspensa";
      return s;
    }
  }

  public interface _IModoRecolha {
    bool is_NaQuinta { get; }
    bool is_PontoEncontro { get; }
    Dafny.ISequence<Dafny.Rune> dtor_local { get; }
    _IModoRecolha DowncastClone();
  }
  public abstract class ModoRecolha : _IModoRecolha {
    public ModoRecolha() {
    }
    private static readonly WasteMeNotSpec._IModoRecolha theDefault = create_NaQuinta();
    public static WasteMeNotSpec._IModoRecolha Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IModoRecolha> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IModoRecolha>(WasteMeNotSpec.ModoRecolha.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IModoRecolha> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IModoRecolha create_NaQuinta() {
      return new ModoRecolha_NaQuinta();
    }
    public static _IModoRecolha create_PontoEncontro(Dafny.ISequence<Dafny.Rune> local) {
      return new ModoRecolha_PontoEncontro(local);
    }
    public bool is_NaQuinta { get { return this is ModoRecolha_NaQuinta; } }
    public bool is_PontoEncontro { get { return this is ModoRecolha_PontoEncontro; } }
    public Dafny.ISequence<Dafny.Rune> dtor_local {
      get {
        var d = this;
        return ((ModoRecolha_PontoEncontro)d)._local;
      }
    }
    public abstract _IModoRecolha DowncastClone();
  }
  public class ModoRecolha_NaQuinta : ModoRecolha {
    public ModoRecolha_NaQuinta() : base() {
    }
    public override _IModoRecolha DowncastClone() {
      if (this is _IModoRecolha dt) { return dt; }
      return new ModoRecolha_NaQuinta();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ModoRecolha_NaQuinta;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ModoRecolha.NaQuinta";
      return s;
    }
  }
  public class ModoRecolha_PontoEncontro : ModoRecolha {
    public readonly Dafny.ISequence<Dafny.Rune> _local;
    public ModoRecolha_PontoEncontro(Dafny.ISequence<Dafny.Rune> local) : base() {
      this._local = local;
    }
    public override _IModoRecolha DowncastClone() {
      if (this is _IModoRecolha dt) { return dt; }
      return new ModoRecolha_PontoEncontro(_local);
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ModoRecolha_PontoEncontro;
      return oth != null && object.Equals(this._local, oth._local);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._local));
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ModoRecolha.PontoEncontro";
      s += "(";
      s += this._local.ToVerbatimString(true);
      s += ")";
      return s;
    }
  }

  public interface _IEstadoAnuncio {
    bool is_PorEnviar { get; }
    bool is_Ativo { get; }
    bool is_Retirado { get; }
    bool is_Expirado { get; }
    _IEstadoAnuncio DowncastClone();
  }
  public abstract class EstadoAnuncio : _IEstadoAnuncio {
    public EstadoAnuncio() {
    }
    private static readonly WasteMeNotSpec._IEstadoAnuncio theDefault = create_PorEnviar();
    public static WasteMeNotSpec._IEstadoAnuncio Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoAnuncio> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoAnuncio>(WasteMeNotSpec.EstadoAnuncio.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoAnuncio> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IEstadoAnuncio create_PorEnviar() {
      return new EstadoAnuncio_PorEnviar();
    }
    public static _IEstadoAnuncio create_Ativo() {
      return new EstadoAnuncio_Ativo();
    }
    public static _IEstadoAnuncio create_Retirado() {
      return new EstadoAnuncio_Retirado();
    }
    public static _IEstadoAnuncio create_Expirado() {
      return new EstadoAnuncio_Expirado();
    }
    public bool is_PorEnviar { get { return this is EstadoAnuncio_PorEnviar; } }
    public bool is_Ativo { get { return this is EstadoAnuncio_Ativo; } }
    public bool is_Retirado { get { return this is EstadoAnuncio_Retirado; } }
    public bool is_Expirado { get { return this is EstadoAnuncio_Expirado; } }
    public static System.Collections.Generic.IEnumerable<_IEstadoAnuncio> AllSingletonConstructors {
      get {
        yield return EstadoAnuncio.create_PorEnviar();
        yield return EstadoAnuncio.create_Ativo();
        yield return EstadoAnuncio.create_Retirado();
        yield return EstadoAnuncio.create_Expirado();
      }
    }
    public abstract _IEstadoAnuncio DowncastClone();
  }
  public class EstadoAnuncio_PorEnviar : EstadoAnuncio {
    public EstadoAnuncio_PorEnviar() : base() {
    }
    public override _IEstadoAnuncio DowncastClone() {
      if (this is _IEstadoAnuncio dt) { return dt; }
      return new EstadoAnuncio_PorEnviar();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoAnuncio_PorEnviar;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoAnuncio.PorEnviar";
      return s;
    }
  }
  public class EstadoAnuncio_Ativo : EstadoAnuncio {
    public EstadoAnuncio_Ativo() : base() {
    }
    public override _IEstadoAnuncio DowncastClone() {
      if (this is _IEstadoAnuncio dt) { return dt; }
      return new EstadoAnuncio_Ativo();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoAnuncio_Ativo;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoAnuncio.Ativo";
      return s;
    }
  }
  public class EstadoAnuncio_Retirado : EstadoAnuncio {
    public EstadoAnuncio_Retirado() : base() {
    }
    public override _IEstadoAnuncio DowncastClone() {
      if (this is _IEstadoAnuncio dt) { return dt; }
      return new EstadoAnuncio_Retirado();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoAnuncio_Retirado;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoAnuncio.Retirado";
      return s;
    }
  }
  public class EstadoAnuncio_Expirado : EstadoAnuncio {
    public EstadoAnuncio_Expirado() : base() {
    }
    public override _IEstadoAnuncio DowncastClone() {
      if (this is _IEstadoAnuncio dt) { return dt; }
      return new EstadoAnuncio_Expirado();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoAnuncio_Expirado;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 3;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoAnuncio.Expirado";
      return s;
    }
  }

  public interface _IEstadoEncomenda {
    bool is_Pendente { get; }
    bool is_Confirmada { get; }
    bool is_Recusada { get; }
    bool is_Entregue { get; }
    bool is_Cancelada { get; }
    _IEstadoEncomenda DowncastClone();
  }
  public abstract class EstadoEncomenda : _IEstadoEncomenda {
    public EstadoEncomenda() {
    }
    private static readonly WasteMeNotSpec._IEstadoEncomenda theDefault = create_Pendente();
    public static WasteMeNotSpec._IEstadoEncomenda Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoEncomenda> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoEncomenda>(WasteMeNotSpec.EstadoEncomenda.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoEncomenda> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IEstadoEncomenda create_Pendente() {
      return new EstadoEncomenda_Pendente();
    }
    public static _IEstadoEncomenda create_Confirmada() {
      return new EstadoEncomenda_Confirmada();
    }
    public static _IEstadoEncomenda create_Recusada() {
      return new EstadoEncomenda_Recusada();
    }
    public static _IEstadoEncomenda create_Entregue() {
      return new EstadoEncomenda_Entregue();
    }
    public static _IEstadoEncomenda create_Cancelada() {
      return new EstadoEncomenda_Cancelada();
    }
    public bool is_Pendente { get { return this is EstadoEncomenda_Pendente; } }
    public bool is_Confirmada { get { return this is EstadoEncomenda_Confirmada; } }
    public bool is_Recusada { get { return this is EstadoEncomenda_Recusada; } }
    public bool is_Entregue { get { return this is EstadoEncomenda_Entregue; } }
    public bool is_Cancelada { get { return this is EstadoEncomenda_Cancelada; } }
    public static System.Collections.Generic.IEnumerable<_IEstadoEncomenda> AllSingletonConstructors {
      get {
        yield return EstadoEncomenda.create_Pendente();
        yield return EstadoEncomenda.create_Confirmada();
        yield return EstadoEncomenda.create_Recusada();
        yield return EstadoEncomenda.create_Entregue();
        yield return EstadoEncomenda.create_Cancelada();
      }
    }
    public abstract _IEstadoEncomenda DowncastClone();
  }
  public class EstadoEncomenda_Pendente : EstadoEncomenda {
    public EstadoEncomenda_Pendente() : base() {
    }
    public override _IEstadoEncomenda DowncastClone() {
      if (this is _IEstadoEncomenda dt) { return dt; }
      return new EstadoEncomenda_Pendente();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoEncomenda_Pendente;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoEncomenda.Pendente";
      return s;
    }
  }
  public class EstadoEncomenda_Confirmada : EstadoEncomenda {
    public EstadoEncomenda_Confirmada() : base() {
    }
    public override _IEstadoEncomenda DowncastClone() {
      if (this is _IEstadoEncomenda dt) { return dt; }
      return new EstadoEncomenda_Confirmada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoEncomenda_Confirmada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoEncomenda.Confirmada";
      return s;
    }
  }
  public class EstadoEncomenda_Recusada : EstadoEncomenda {
    public EstadoEncomenda_Recusada() : base() {
    }
    public override _IEstadoEncomenda DowncastClone() {
      if (this is _IEstadoEncomenda dt) { return dt; }
      return new EstadoEncomenda_Recusada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoEncomenda_Recusada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoEncomenda.Recusada";
      return s;
    }
  }
  public class EstadoEncomenda_Entregue : EstadoEncomenda {
    public EstadoEncomenda_Entregue() : base() {
    }
    public override _IEstadoEncomenda DowncastClone() {
      if (this is _IEstadoEncomenda dt) { return dt; }
      return new EstadoEncomenda_Entregue();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoEncomenda_Entregue;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 3;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoEncomenda.Entregue";
      return s;
    }
  }
  public class EstadoEncomenda_Cancelada : EstadoEncomenda {
    public EstadoEncomenda_Cancelada() : base() {
    }
    public override _IEstadoEncomenda DowncastClone() {
      if (this is _IEstadoEncomenda dt) { return dt; }
      return new EstadoEncomenda_Cancelada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoEncomenda_Cancelada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 4;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoEncomenda.Cancelada";
      return s;
    }
  }

  public interface _IEstadoNegociacao {
    bool is_Aberta { get; }
    bool is_Contraproposta { get; }
    bool is_Aceite { get; }
    bool is_Rejeitada { get; }
    bool is_Retirada { get; }
    bool is_Encomendada { get; }
    _IEstadoNegociacao DowncastClone();
  }
  public abstract class EstadoNegociacao : _IEstadoNegociacao {
    public EstadoNegociacao() {
    }
    private static readonly WasteMeNotSpec._IEstadoNegociacao theDefault = create_Aberta();
    public static WasteMeNotSpec._IEstadoNegociacao Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoNegociacao> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoNegociacao>(WasteMeNotSpec.EstadoNegociacao.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IEstadoNegociacao> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IEstadoNegociacao create_Aberta() {
      return new EstadoNegociacao_Aberta();
    }
    public static _IEstadoNegociacao create_Contraproposta() {
      return new EstadoNegociacao_Contraproposta();
    }
    public static _IEstadoNegociacao create_Aceite() {
      return new EstadoNegociacao_Aceite();
    }
    public static _IEstadoNegociacao create_Rejeitada() {
      return new EstadoNegociacao_Rejeitada();
    }
    public static _IEstadoNegociacao create_Retirada() {
      return new EstadoNegociacao_Retirada();
    }
    public static _IEstadoNegociacao create_Encomendada() {
      return new EstadoNegociacao_Encomendada();
    }
    public bool is_Aberta { get { return this is EstadoNegociacao_Aberta; } }
    public bool is_Contraproposta { get { return this is EstadoNegociacao_Contraproposta; } }
    public bool is_Aceite { get { return this is EstadoNegociacao_Aceite; } }
    public bool is_Rejeitada { get { return this is EstadoNegociacao_Rejeitada; } }
    public bool is_Retirada { get { return this is EstadoNegociacao_Retirada; } }
    public bool is_Encomendada { get { return this is EstadoNegociacao_Encomendada; } }
    public static System.Collections.Generic.IEnumerable<_IEstadoNegociacao> AllSingletonConstructors {
      get {
        yield return EstadoNegociacao.create_Aberta();
        yield return EstadoNegociacao.create_Contraproposta();
        yield return EstadoNegociacao.create_Aceite();
        yield return EstadoNegociacao.create_Rejeitada();
        yield return EstadoNegociacao.create_Retirada();
        yield return EstadoNegociacao.create_Encomendada();
      }
    }
    public abstract _IEstadoNegociacao DowncastClone();
  }
  public class EstadoNegociacao_Aberta : EstadoNegociacao {
    public EstadoNegociacao_Aberta() : base() {
    }
    public override _IEstadoNegociacao DowncastClone() {
      if (this is _IEstadoNegociacao dt) { return dt; }
      return new EstadoNegociacao_Aberta();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoNegociacao_Aberta;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoNegociacao.Aberta";
      return s;
    }
  }
  public class EstadoNegociacao_Contraproposta : EstadoNegociacao {
    public EstadoNegociacao_Contraproposta() : base() {
    }
    public override _IEstadoNegociacao DowncastClone() {
      if (this is _IEstadoNegociacao dt) { return dt; }
      return new EstadoNegociacao_Contraproposta();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoNegociacao_Contraproposta;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoNegociacao.Contraproposta";
      return s;
    }
  }
  public class EstadoNegociacao_Aceite : EstadoNegociacao {
    public EstadoNegociacao_Aceite() : base() {
    }
    public override _IEstadoNegociacao DowncastClone() {
      if (this is _IEstadoNegociacao dt) { return dt; }
      return new EstadoNegociacao_Aceite();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoNegociacao_Aceite;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoNegociacao.Aceite";
      return s;
    }
  }
  public class EstadoNegociacao_Rejeitada : EstadoNegociacao {
    public EstadoNegociacao_Rejeitada() : base() {
    }
    public override _IEstadoNegociacao DowncastClone() {
      if (this is _IEstadoNegociacao dt) { return dt; }
      return new EstadoNegociacao_Rejeitada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoNegociacao_Rejeitada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 3;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoNegociacao.Rejeitada";
      return s;
    }
  }
  public class EstadoNegociacao_Retirada : EstadoNegociacao {
    public EstadoNegociacao_Retirada() : base() {
    }
    public override _IEstadoNegociacao DowncastClone() {
      if (this is _IEstadoNegociacao dt) { return dt; }
      return new EstadoNegociacao_Retirada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoNegociacao_Retirada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 4;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoNegociacao.Retirada";
      return s;
    }
  }
  public class EstadoNegociacao_Encomendada : EstadoNegociacao {
    public EstadoNegociacao_Encomendada() : base() {
    }
    public override _IEstadoNegociacao DowncastClone() {
      if (this is _IEstadoNegociacao dt) { return dt; }
      return new EstadoNegociacao_Encomendada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.EstadoNegociacao_Encomendada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 5;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.EstadoNegociacao.Encomendada";
      return s;
    }
  }

  public interface _ISugestaoFoto {
    bool is_SemSugestao { get; }
    bool is_Sugestao { get; }
    Dafny.ISequence<Dafny.Rune> dtor_produto { get; }
    BigInteger dtor_quantidadeKg { get; }
    _ISugestaoFoto DowncastClone();
  }
  public abstract class SugestaoFoto : _ISugestaoFoto {
    public SugestaoFoto() {
    }
    private static readonly WasteMeNotSpec._ISugestaoFoto theDefault = create_SemSugestao();
    public static WasteMeNotSpec._ISugestaoFoto Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._ISugestaoFoto> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._ISugestaoFoto>(WasteMeNotSpec.SugestaoFoto.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._ISugestaoFoto> _TypeDescriptor() {
      return _TYPE;
    }
    public static _ISugestaoFoto create_SemSugestao() {
      return new SugestaoFoto_SemSugestao();
    }
    public static _ISugestaoFoto create_Sugestao(Dafny.ISequence<Dafny.Rune> produto, BigInteger quantidadeKg) {
      return new SugestaoFoto_Sugestao(produto, quantidadeKg);
    }
    public bool is_SemSugestao { get { return this is SugestaoFoto_SemSugestao; } }
    public bool is_Sugestao { get { return this is SugestaoFoto_Sugestao; } }
    public Dafny.ISequence<Dafny.Rune> dtor_produto {
      get {
        var d = this;
        return ((SugestaoFoto_Sugestao)d)._produto;
      }
    }
    public BigInteger dtor_quantidadeKg {
      get {
        var d = this;
        return ((SugestaoFoto_Sugestao)d)._quantidadeKg;
      }
    }
    public abstract _ISugestaoFoto DowncastClone();
  }
  public class SugestaoFoto_SemSugestao : SugestaoFoto {
    public SugestaoFoto_SemSugestao() : base() {
    }
    public override _ISugestaoFoto DowncastClone() {
      if (this is _ISugestaoFoto dt) { return dt; }
      return new SugestaoFoto_SemSugestao();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.SugestaoFoto_SemSugestao;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.SugestaoFoto.SemSugestao";
      return s;
    }
  }
  public class SugestaoFoto_Sugestao : SugestaoFoto {
    public readonly Dafny.ISequence<Dafny.Rune> _produto;
    public readonly BigInteger _quantidadeKg;
    public SugestaoFoto_Sugestao(Dafny.ISequence<Dafny.Rune> produto, BigInteger quantidadeKg) : base() {
      this._produto = produto;
      this._quantidadeKg = quantidadeKg;
    }
    public override _ISugestaoFoto DowncastClone() {
      if (this is _ISugestaoFoto dt) { return dt; }
      return new SugestaoFoto_Sugestao(_produto, _quantidadeKg);
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.SugestaoFoto_Sugestao;
      return oth != null && object.Equals(this._produto, oth._produto) && this._quantidadeKg == oth._quantidadeKg;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._produto));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._quantidadeKg));
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.SugestaoFoto.Sugestao";
      s += "(";
      s += this._produto.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._quantidadeKg);
      s += ")";
      return s;
    }
  }

  public interface _IUtilizador {
    bool is_Utilizador { get; }
    Dafny.ISequence<Dafny.Rune> dtor_id { get; }
    Dafny.ISequence<Dafny.Rune> dtor_nome { get; }
    WasteMeNotSpec._IPapel dtor_papel { get; }
    WasteMeNotSpec._IEstadoConta dtor_estadoConta { get; }
    Dafny.ISequence<Dafny.Rune> dtor_localQuinta { get; }
    BigInteger dtor_somaEstrelas { get; }
    BigInteger dtor_totalAvaliacoes { get; }
    _IUtilizador DowncastClone();
  }
  public class Utilizador : _IUtilizador {
    public readonly Dafny.ISequence<Dafny.Rune> _id;
    public readonly Dafny.ISequence<Dafny.Rune> _nome;
    public readonly WasteMeNotSpec._IPapel _papel;
    public readonly WasteMeNotSpec._IEstadoConta _estadoConta;
    public readonly Dafny.ISequence<Dafny.Rune> _localQuinta;
    public readonly BigInteger _somaEstrelas;
    public readonly BigInteger _totalAvaliacoes;
    public Utilizador(Dafny.ISequence<Dafny.Rune> id, Dafny.ISequence<Dafny.Rune> nome, WasteMeNotSpec._IPapel papel, WasteMeNotSpec._IEstadoConta estadoConta, Dafny.ISequence<Dafny.Rune> localQuinta, BigInteger somaEstrelas, BigInteger totalAvaliacoes) {
      this._id = id;
      this._nome = nome;
      this._papel = papel;
      this._estadoConta = estadoConta;
      this._localQuinta = localQuinta;
      this._somaEstrelas = somaEstrelas;
      this._totalAvaliacoes = totalAvaliacoes;
    }
    public _IUtilizador DowncastClone() {
      if (this is _IUtilizador dt) { return dt; }
      return new Utilizador(_id, _nome, _papel, _estadoConta, _localQuinta, _somaEstrelas, _totalAvaliacoes);
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Utilizador;
      return oth != null && object.Equals(this._id, oth._id) && object.Equals(this._nome, oth._nome) && object.Equals(this._papel, oth._papel) && object.Equals(this._estadoConta, oth._estadoConta) && object.Equals(this._localQuinta, oth._localQuinta) && this._somaEstrelas == oth._somaEstrelas && this._totalAvaliacoes == oth._totalAvaliacoes;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._id));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._nome));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._papel));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._estadoConta));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._localQuinta));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._somaEstrelas));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._totalAvaliacoes));
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Utilizador.Utilizador";
      s += "(";
      s += this._id.ToVerbatimString(true);
      s += ", ";
      s += this._nome.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._papel);
      s += ", ";
      s += Dafny.Helpers.ToString(this._estadoConta);
      s += ", ";
      s += this._localQuinta.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._somaEstrelas);
      s += ", ";
      s += Dafny.Helpers.ToString(this._totalAvaliacoes);
      s += ")";
      return s;
    }
    private static readonly WasteMeNotSpec._IUtilizador theDefault = create(Dafny.Sequence<Dafny.Rune>.Empty, Dafny.Sequence<Dafny.Rune>.Empty, WasteMeNotSpec.Papel.Default(), WasteMeNotSpec.EstadoConta.Default(), Dafny.Sequence<Dafny.Rune>.Empty, BigInteger.Zero, BigInteger.Zero);
    public static WasteMeNotSpec._IUtilizador Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IUtilizador> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IUtilizador>(WasteMeNotSpec.Utilizador.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IUtilizador> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IUtilizador create(Dafny.ISequence<Dafny.Rune> id, Dafny.ISequence<Dafny.Rune> nome, WasteMeNotSpec._IPapel papel, WasteMeNotSpec._IEstadoConta estadoConta, Dafny.ISequence<Dafny.Rune> localQuinta, BigInteger somaEstrelas, BigInteger totalAvaliacoes) {
      return new Utilizador(id, nome, papel, estadoConta, localQuinta, somaEstrelas, totalAvaliacoes);
    }
    public static _IUtilizador create_Utilizador(Dafny.ISequence<Dafny.Rune> id, Dafny.ISequence<Dafny.Rune> nome, WasteMeNotSpec._IPapel papel, WasteMeNotSpec._IEstadoConta estadoConta, Dafny.ISequence<Dafny.Rune> localQuinta, BigInteger somaEstrelas, BigInteger totalAvaliacoes) {
      return create(id, nome, papel, estadoConta, localQuinta, somaEstrelas, totalAvaliacoes);
    }
    public bool is_Utilizador { get { return true; } }
    public Dafny.ISequence<Dafny.Rune> dtor_id {
      get {
        return this._id;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_nome {
      get {
        return this._nome;
      }
    }
    public WasteMeNotSpec._IPapel dtor_papel {
      get {
        return this._papel;
      }
    }
    public WasteMeNotSpec._IEstadoConta dtor_estadoConta {
      get {
        return this._estadoConta;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_localQuinta {
      get {
        return this._localQuinta;
      }
    }
    public BigInteger dtor_somaEstrelas {
      get {
        return this._somaEstrelas;
      }
    }
    public BigInteger dtor_totalAvaliacoes {
      get {
        return this._totalAvaliacoes;
      }
    }
  }

  public interface _IRascunhoAnuncio {
    bool is_RascunhoAnuncio { get; }
    Dafny.ISequence<Dafny.Rune> dtor_produtorId { get; }
    bool dtor_temFoto { get; }
    WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> dtor_produto { get; }
    WasteMeNotSpec._IOption<BigInteger> dtor_quantidadeKg { get; }
    WasteMeNotSpec._IOption<BigInteger> dtor_precoCentimos { get; }
    WasteMeNotSpec._IOption<WasteMeNotSpec._IModoRecolha> dtor_modoRecolha { get; }
    bool dtor_permiteEntrega { get; }
    BigInteger dtor_taxaEntregaCentimos { get; }
    WasteMeNotSpec._IOption<BigInteger> dtor_disponivelAte { get; }
    _IRascunhoAnuncio DowncastClone();
  }
  public class RascunhoAnuncio : _IRascunhoAnuncio {
    public readonly Dafny.ISequence<Dafny.Rune> _produtorId;
    public readonly bool _temFoto;
    public readonly WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> _produto;
    public readonly WasteMeNotSpec._IOption<BigInteger> _quantidadeKg;
    public readonly WasteMeNotSpec._IOption<BigInteger> _precoCentimos;
    public readonly WasteMeNotSpec._IOption<WasteMeNotSpec._IModoRecolha> _modoRecolha;
    public readonly bool _permiteEntrega;
    public readonly BigInteger _taxaEntregaCentimos;
    public readonly WasteMeNotSpec._IOption<BigInteger> _disponivelAte;
    public RascunhoAnuncio(Dafny.ISequence<Dafny.Rune> produtorId, bool temFoto, WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> produto, WasteMeNotSpec._IOption<BigInteger> quantidadeKg, WasteMeNotSpec._IOption<BigInteger> precoCentimos, WasteMeNotSpec._IOption<WasteMeNotSpec._IModoRecolha> modoRecolha, bool permiteEntrega, BigInteger taxaEntregaCentimos, WasteMeNotSpec._IOption<BigInteger> disponivelAte) {
      this._produtorId = produtorId;
      this._temFoto = temFoto;
      this._produto = produto;
      this._quantidadeKg = quantidadeKg;
      this._precoCentimos = precoCentimos;
      this._modoRecolha = modoRecolha;
      this._permiteEntrega = permiteEntrega;
      this._taxaEntregaCentimos = taxaEntregaCentimos;
      this._disponivelAte = disponivelAte;
    }
    public _IRascunhoAnuncio DowncastClone() {
      if (this is _IRascunhoAnuncio dt) { return dt; }
      return new RascunhoAnuncio(_produtorId, _temFoto, _produto, _quantidadeKg, _precoCentimos, _modoRecolha, _permiteEntrega, _taxaEntregaCentimos, _disponivelAte);
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.RascunhoAnuncio;
      return oth != null && object.Equals(this._produtorId, oth._produtorId) && this._temFoto == oth._temFoto && object.Equals(this._produto, oth._produto) && object.Equals(this._quantidadeKg, oth._quantidadeKg) && object.Equals(this._precoCentimos, oth._precoCentimos) && object.Equals(this._modoRecolha, oth._modoRecolha) && this._permiteEntrega == oth._permiteEntrega && this._taxaEntregaCentimos == oth._taxaEntregaCentimos && object.Equals(this._disponivelAte, oth._disponivelAte);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._produtorId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._temFoto));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._produto));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._quantidadeKg));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._precoCentimos));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._modoRecolha));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._permiteEntrega));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._taxaEntregaCentimos));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._disponivelAte));
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.RascunhoAnuncio.RascunhoAnuncio";
      s += "(";
      s += this._produtorId.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._temFoto);
      s += ", ";
      s += Dafny.Helpers.ToString(this._produto);
      s += ", ";
      s += Dafny.Helpers.ToString(this._quantidadeKg);
      s += ", ";
      s += Dafny.Helpers.ToString(this._precoCentimos);
      s += ", ";
      s += Dafny.Helpers.ToString(this._modoRecolha);
      s += ", ";
      s += Dafny.Helpers.ToString(this._permiteEntrega);
      s += ", ";
      s += Dafny.Helpers.ToString(this._taxaEntregaCentimos);
      s += ", ";
      s += Dafny.Helpers.ToString(this._disponivelAte);
      s += ")";
      return s;
    }
    private static readonly WasteMeNotSpec._IRascunhoAnuncio theDefault = create(Dafny.Sequence<Dafny.Rune>.Empty, false, WasteMeNotSpec.Option<Dafny.ISequence<Dafny.Rune>>.Default(), WasteMeNotSpec.Option<BigInteger>.Default(), WasteMeNotSpec.Option<BigInteger>.Default(), WasteMeNotSpec.Option<WasteMeNotSpec._IModoRecolha>.Default(), false, BigInteger.Zero, WasteMeNotSpec.Option<BigInteger>.Default());
    public static WasteMeNotSpec._IRascunhoAnuncio Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IRascunhoAnuncio> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IRascunhoAnuncio>(WasteMeNotSpec.RascunhoAnuncio.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IRascunhoAnuncio> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IRascunhoAnuncio create(Dafny.ISequence<Dafny.Rune> produtorId, bool temFoto, WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> produto, WasteMeNotSpec._IOption<BigInteger> quantidadeKg, WasteMeNotSpec._IOption<BigInteger> precoCentimos, WasteMeNotSpec._IOption<WasteMeNotSpec._IModoRecolha> modoRecolha, bool permiteEntrega, BigInteger taxaEntregaCentimos, WasteMeNotSpec._IOption<BigInteger> disponivelAte) {
      return new RascunhoAnuncio(produtorId, temFoto, produto, quantidadeKg, precoCentimos, modoRecolha, permiteEntrega, taxaEntregaCentimos, disponivelAte);
    }
    public static _IRascunhoAnuncio create_RascunhoAnuncio(Dafny.ISequence<Dafny.Rune> produtorId, bool temFoto, WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> produto, WasteMeNotSpec._IOption<BigInteger> quantidadeKg, WasteMeNotSpec._IOption<BigInteger> precoCentimos, WasteMeNotSpec._IOption<WasteMeNotSpec._IModoRecolha> modoRecolha, bool permiteEntrega, BigInteger taxaEntregaCentimos, WasteMeNotSpec._IOption<BigInteger> disponivelAte) {
      return create(produtorId, temFoto, produto, quantidadeKg, precoCentimos, modoRecolha, permiteEntrega, taxaEntregaCentimos, disponivelAte);
    }
    public bool is_RascunhoAnuncio { get { return true; } }
    public Dafny.ISequence<Dafny.Rune> dtor_produtorId {
      get {
        return this._produtorId;
      }
    }
    public bool dtor_temFoto {
      get {
        return this._temFoto;
      }
    }
    public WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> dtor_produto {
      get {
        return this._produto;
      }
    }
    public WasteMeNotSpec._IOption<BigInteger> dtor_quantidadeKg {
      get {
        return this._quantidadeKg;
      }
    }
    public WasteMeNotSpec._IOption<BigInteger> dtor_precoCentimos {
      get {
        return this._precoCentimos;
      }
    }
    public WasteMeNotSpec._IOption<WasteMeNotSpec._IModoRecolha> dtor_modoRecolha {
      get {
        return this._modoRecolha;
      }
    }
    public bool dtor_permiteEntrega {
      get {
        return this._permiteEntrega;
      }
    }
    public BigInteger dtor_taxaEntregaCentimos {
      get {
        return this._taxaEntregaCentimos;
      }
    }
    public WasteMeNotSpec._IOption<BigInteger> dtor_disponivelAte {
      get {
        return this._disponivelAte;
      }
    }
  }

  public interface _IAnuncio {
    bool is_Anuncio { get; }
    BigInteger dtor_id { get; }
    Dafny.ISequence<Dafny.Rune> dtor_produtorId { get; }
    bool dtor_temFoto { get; }
    Dafny.ISequence<Dafny.Rune> dtor_produto { get; }
    BigInteger dtor_quantidadeInicialKg { get; }
    BigInteger dtor_qtdDisponivelKg { get; }
    BigInteger dtor_precoCentimos { get; }
    Dafny.ISequence<Dafny.Rune> dtor_localRecolhaPublico { get; }
    WasteMeNotSpec._IModoRecolha dtor_modoRecolha { get; }
    bool dtor_permiteEntrega { get; }
    BigInteger dtor_taxaEntregaCentimos { get; }
    BigInteger dtor_disponivelAte { get; }
    WasteMeNotSpec._IEstadoAnuncio dtor_estado { get; }
    _IAnuncio DowncastClone();
  }
  public class Anuncio : _IAnuncio {
    public readonly BigInteger _id;
    public readonly Dafny.ISequence<Dafny.Rune> _produtorId;
    public readonly bool _temFoto;
    public readonly Dafny.ISequence<Dafny.Rune> _produto;
    public readonly BigInteger _quantidadeInicialKg;
    public readonly BigInteger _qtdDisponivelKg;
    public readonly BigInteger _precoCentimos;
    public readonly Dafny.ISequence<Dafny.Rune> _localRecolhaPublico;
    public readonly WasteMeNotSpec._IModoRecolha _modoRecolha;
    public readonly bool _permiteEntrega;
    public readonly BigInteger _taxaEntregaCentimos;
    public readonly BigInteger _disponivelAte;
    public readonly WasteMeNotSpec._IEstadoAnuncio _estado;
    public Anuncio(BigInteger id, Dafny.ISequence<Dafny.Rune> produtorId, bool temFoto, Dafny.ISequence<Dafny.Rune> produto, BigInteger quantidadeInicialKg, BigInteger qtdDisponivelKg, BigInteger precoCentimos, Dafny.ISequence<Dafny.Rune> localRecolhaPublico, WasteMeNotSpec._IModoRecolha modoRecolha, bool permiteEntrega, BigInteger taxaEntregaCentimos, BigInteger disponivelAte, WasteMeNotSpec._IEstadoAnuncio estado) {
      this._id = id;
      this._produtorId = produtorId;
      this._temFoto = temFoto;
      this._produto = produto;
      this._quantidadeInicialKg = quantidadeInicialKg;
      this._qtdDisponivelKg = qtdDisponivelKg;
      this._precoCentimos = precoCentimos;
      this._localRecolhaPublico = localRecolhaPublico;
      this._modoRecolha = modoRecolha;
      this._permiteEntrega = permiteEntrega;
      this._taxaEntregaCentimos = taxaEntregaCentimos;
      this._disponivelAte = disponivelAte;
      this._estado = estado;
    }
    public _IAnuncio DowncastClone() {
      if (this is _IAnuncio dt) { return dt; }
      return new Anuncio(_id, _produtorId, _temFoto, _produto, _quantidadeInicialKg, _qtdDisponivelKg, _precoCentimos, _localRecolhaPublico, _modoRecolha, _permiteEntrega, _taxaEntregaCentimos, _disponivelAte, _estado);
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Anuncio;
      return oth != null && this._id == oth._id && object.Equals(this._produtorId, oth._produtorId) && this._temFoto == oth._temFoto && object.Equals(this._produto, oth._produto) && this._quantidadeInicialKg == oth._quantidadeInicialKg && this._qtdDisponivelKg == oth._qtdDisponivelKg && this._precoCentimos == oth._precoCentimos && object.Equals(this._localRecolhaPublico, oth._localRecolhaPublico) && object.Equals(this._modoRecolha, oth._modoRecolha) && this._permiteEntrega == oth._permiteEntrega && this._taxaEntregaCentimos == oth._taxaEntregaCentimos && this._disponivelAte == oth._disponivelAte && object.Equals(this._estado, oth._estado);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._id));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._produtorId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._temFoto));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._produto));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._quantidadeInicialKg));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._qtdDisponivelKg));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._precoCentimos));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._localRecolhaPublico));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._modoRecolha));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._permiteEntrega));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._taxaEntregaCentimos));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._disponivelAte));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._estado));
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Anuncio.Anuncio";
      s += "(";
      s += Dafny.Helpers.ToString(this._id);
      s += ", ";
      s += this._produtorId.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._temFoto);
      s += ", ";
      s += this._produto.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._quantidadeInicialKg);
      s += ", ";
      s += Dafny.Helpers.ToString(this._qtdDisponivelKg);
      s += ", ";
      s += Dafny.Helpers.ToString(this._precoCentimos);
      s += ", ";
      s += this._localRecolhaPublico.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._modoRecolha);
      s += ", ";
      s += Dafny.Helpers.ToString(this._permiteEntrega);
      s += ", ";
      s += Dafny.Helpers.ToString(this._taxaEntregaCentimos);
      s += ", ";
      s += Dafny.Helpers.ToString(this._disponivelAte);
      s += ", ";
      s += Dafny.Helpers.ToString(this._estado);
      s += ")";
      return s;
    }
    private static readonly WasteMeNotSpec._IAnuncio theDefault = create(BigInteger.Zero, Dafny.Sequence<Dafny.Rune>.Empty, false, Dafny.Sequence<Dafny.Rune>.Empty, BigInteger.Zero, BigInteger.Zero, BigInteger.Zero, Dafny.Sequence<Dafny.Rune>.Empty, WasteMeNotSpec.ModoRecolha.Default(), false, BigInteger.Zero, BigInteger.Zero, WasteMeNotSpec.EstadoAnuncio.Default());
    public static WasteMeNotSpec._IAnuncio Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IAnuncio> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IAnuncio>(WasteMeNotSpec.Anuncio.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IAnuncio> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IAnuncio create(BigInteger id, Dafny.ISequence<Dafny.Rune> produtorId, bool temFoto, Dafny.ISequence<Dafny.Rune> produto, BigInteger quantidadeInicialKg, BigInteger qtdDisponivelKg, BigInteger precoCentimos, Dafny.ISequence<Dafny.Rune> localRecolhaPublico, WasteMeNotSpec._IModoRecolha modoRecolha, bool permiteEntrega, BigInteger taxaEntregaCentimos, BigInteger disponivelAte, WasteMeNotSpec._IEstadoAnuncio estado) {
      return new Anuncio(id, produtorId, temFoto, produto, quantidadeInicialKg, qtdDisponivelKg, precoCentimos, localRecolhaPublico, modoRecolha, permiteEntrega, taxaEntregaCentimos, disponivelAte, estado);
    }
    public static _IAnuncio create_Anuncio(BigInteger id, Dafny.ISequence<Dafny.Rune> produtorId, bool temFoto, Dafny.ISequence<Dafny.Rune> produto, BigInteger quantidadeInicialKg, BigInteger qtdDisponivelKg, BigInteger precoCentimos, Dafny.ISequence<Dafny.Rune> localRecolhaPublico, WasteMeNotSpec._IModoRecolha modoRecolha, bool permiteEntrega, BigInteger taxaEntregaCentimos, BigInteger disponivelAte, WasteMeNotSpec._IEstadoAnuncio estado) {
      return create(id, produtorId, temFoto, produto, quantidadeInicialKg, qtdDisponivelKg, precoCentimos, localRecolhaPublico, modoRecolha, permiteEntrega, taxaEntregaCentimos, disponivelAte, estado);
    }
    public bool is_Anuncio { get { return true; } }
    public BigInteger dtor_id {
      get {
        return this._id;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_produtorId {
      get {
        return this._produtorId;
      }
    }
    public bool dtor_temFoto {
      get {
        return this._temFoto;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_produto {
      get {
        return this._produto;
      }
    }
    public BigInteger dtor_quantidadeInicialKg {
      get {
        return this._quantidadeInicialKg;
      }
    }
    public BigInteger dtor_qtdDisponivelKg {
      get {
        return this._qtdDisponivelKg;
      }
    }
    public BigInteger dtor_precoCentimos {
      get {
        return this._precoCentimos;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_localRecolhaPublico {
      get {
        return this._localRecolhaPublico;
      }
    }
    public WasteMeNotSpec._IModoRecolha dtor_modoRecolha {
      get {
        return this._modoRecolha;
      }
    }
    public bool dtor_permiteEntrega {
      get {
        return this._permiteEntrega;
      }
    }
    public BigInteger dtor_taxaEntregaCentimos {
      get {
        return this._taxaEntregaCentimos;
      }
    }
    public BigInteger dtor_disponivelAte {
      get {
        return this._disponivelAte;
      }
    }
    public WasteMeNotSpec._IEstadoAnuncio dtor_estado {
      get {
        return this._estado;
      }
    }
  }

  public interface _IEncomenda {
    bool is_Encomenda { get; }
    BigInteger dtor_id { get; }
    BigInteger dtor_anuncioId { get; }
    Dafny.ISequence<Dafny.Rune> dtor_compradorId { get; }
    Dafny.ISequence<Dafny.Rune> dtor_produtorId { get; }
    WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> dtor_transportadorId { get; }
    BigInteger dtor_qtdReservadaKg { get; }
    BigInteger dtor_precoAcordadoCentimos { get; }
    WasteMeNotSpec._IEstadoEncomenda dtor_estado { get; }
    _IEncomenda DowncastClone();
  }
  public class Encomenda : _IEncomenda {
    public readonly BigInteger _id;
    public readonly BigInteger _anuncioId;
    public readonly Dafny.ISequence<Dafny.Rune> _compradorId;
    public readonly Dafny.ISequence<Dafny.Rune> _produtorId;
    public readonly WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> _transportadorId;
    public readonly BigInteger _qtdReservadaKg;
    public readonly BigInteger _precoAcordadoCentimos;
    public readonly WasteMeNotSpec._IEstadoEncomenda _estado;
    public Encomenda(BigInteger id, BigInteger anuncioId, Dafny.ISequence<Dafny.Rune> compradorId, Dafny.ISequence<Dafny.Rune> produtorId, WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> transportadorId, BigInteger qtdReservadaKg, BigInteger precoAcordadoCentimos, WasteMeNotSpec._IEstadoEncomenda estado) {
      this._id = id;
      this._anuncioId = anuncioId;
      this._compradorId = compradorId;
      this._produtorId = produtorId;
      this._transportadorId = transportadorId;
      this._qtdReservadaKg = qtdReservadaKg;
      this._precoAcordadoCentimos = precoAcordadoCentimos;
      this._estado = estado;
    }
    public _IEncomenda DowncastClone() {
      if (this is _IEncomenda dt) { return dt; }
      return new Encomenda(_id, _anuncioId, _compradorId, _produtorId, _transportadorId, _qtdReservadaKg, _precoAcordadoCentimos, _estado);
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Encomenda;
      return oth != null && this._id == oth._id && this._anuncioId == oth._anuncioId && object.Equals(this._compradorId, oth._compradorId) && object.Equals(this._produtorId, oth._produtorId) && object.Equals(this._transportadorId, oth._transportadorId) && this._qtdReservadaKg == oth._qtdReservadaKg && this._precoAcordadoCentimos == oth._precoAcordadoCentimos && object.Equals(this._estado, oth._estado);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._id));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._anuncioId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._compradorId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._produtorId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._transportadorId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._qtdReservadaKg));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._precoAcordadoCentimos));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._estado));
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Encomenda.Encomenda";
      s += "(";
      s += Dafny.Helpers.ToString(this._id);
      s += ", ";
      s += Dafny.Helpers.ToString(this._anuncioId);
      s += ", ";
      s += this._compradorId.ToVerbatimString(true);
      s += ", ";
      s += this._produtorId.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._transportadorId);
      s += ", ";
      s += Dafny.Helpers.ToString(this._qtdReservadaKg);
      s += ", ";
      s += Dafny.Helpers.ToString(this._precoAcordadoCentimos);
      s += ", ";
      s += Dafny.Helpers.ToString(this._estado);
      s += ")";
      return s;
    }
    private static readonly WasteMeNotSpec._IEncomenda theDefault = create(BigInteger.Zero, BigInteger.Zero, Dafny.Sequence<Dafny.Rune>.Empty, Dafny.Sequence<Dafny.Rune>.Empty, WasteMeNotSpec.Option<Dafny.ISequence<Dafny.Rune>>.Default(), BigInteger.Zero, BigInteger.Zero, WasteMeNotSpec.EstadoEncomenda.Default());
    public static WasteMeNotSpec._IEncomenda Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IEncomenda> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IEncomenda>(WasteMeNotSpec.Encomenda.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IEncomenda> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IEncomenda create(BigInteger id, BigInteger anuncioId, Dafny.ISequence<Dafny.Rune> compradorId, Dafny.ISequence<Dafny.Rune> produtorId, WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> transportadorId, BigInteger qtdReservadaKg, BigInteger precoAcordadoCentimos, WasteMeNotSpec._IEstadoEncomenda estado) {
      return new Encomenda(id, anuncioId, compradorId, produtorId, transportadorId, qtdReservadaKg, precoAcordadoCentimos, estado);
    }
    public static _IEncomenda create_Encomenda(BigInteger id, BigInteger anuncioId, Dafny.ISequence<Dafny.Rune> compradorId, Dafny.ISequence<Dafny.Rune> produtorId, WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> transportadorId, BigInteger qtdReservadaKg, BigInteger precoAcordadoCentimos, WasteMeNotSpec._IEstadoEncomenda estado) {
      return create(id, anuncioId, compradorId, produtorId, transportadorId, qtdReservadaKg, precoAcordadoCentimos, estado);
    }
    public bool is_Encomenda { get { return true; } }
    public BigInteger dtor_id {
      get {
        return this._id;
      }
    }
    public BigInteger dtor_anuncioId {
      get {
        return this._anuncioId;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_compradorId {
      get {
        return this._compradorId;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_produtorId {
      get {
        return this._produtorId;
      }
    }
    public WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> dtor_transportadorId {
      get {
        return this._transportadorId;
      }
    }
    public BigInteger dtor_qtdReservadaKg {
      get {
        return this._qtdReservadaKg;
      }
    }
    public BigInteger dtor_precoAcordadoCentimos {
      get {
        return this._precoAcordadoCentimos;
      }
    }
    public WasteMeNotSpec._IEstadoEncomenda dtor_estado {
      get {
        return this._estado;
      }
    }
  }

  public interface _IAvaliacao {
    bool is_Avaliacao { get; }
    BigInteger dtor_id { get; }
    BigInteger dtor_encomendaId { get; }
    Dafny.ISequence<Dafny.Rune> dtor_avaliadorId { get; }
    Dafny.ISequence<Dafny.Rune> dtor_avaliadoId { get; }
    BigInteger dtor_notaEstrelas { get; }
    Dafny.ISequence<Dafny.Rune> dtor_comentario { get; }
    _IAvaliacao DowncastClone();
  }
  public class Avaliacao : _IAvaliacao {
    public readonly BigInteger _id;
    public readonly BigInteger _encomendaId;
    public readonly Dafny.ISequence<Dafny.Rune> _avaliadorId;
    public readonly Dafny.ISequence<Dafny.Rune> _avaliadoId;
    public readonly BigInteger _notaEstrelas;
    public readonly Dafny.ISequence<Dafny.Rune> _comentario;
    public Avaliacao(BigInteger id, BigInteger encomendaId, Dafny.ISequence<Dafny.Rune> avaliadorId, Dafny.ISequence<Dafny.Rune> avaliadoId, BigInteger notaEstrelas, Dafny.ISequence<Dafny.Rune> comentario) {
      this._id = id;
      this._encomendaId = encomendaId;
      this._avaliadorId = avaliadorId;
      this._avaliadoId = avaliadoId;
      this._notaEstrelas = notaEstrelas;
      this._comentario = comentario;
    }
    public _IAvaliacao DowncastClone() {
      if (this is _IAvaliacao dt) { return dt; }
      return new Avaliacao(_id, _encomendaId, _avaliadorId, _avaliadoId, _notaEstrelas, _comentario);
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Avaliacao;
      return oth != null && this._id == oth._id && this._encomendaId == oth._encomendaId && object.Equals(this._avaliadorId, oth._avaliadorId) && object.Equals(this._avaliadoId, oth._avaliadoId) && this._notaEstrelas == oth._notaEstrelas && object.Equals(this._comentario, oth._comentario);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._id));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._encomendaId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._avaliadorId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._avaliadoId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._notaEstrelas));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._comentario));
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Avaliacao.Avaliacao";
      s += "(";
      s += Dafny.Helpers.ToString(this._id);
      s += ", ";
      s += Dafny.Helpers.ToString(this._encomendaId);
      s += ", ";
      s += this._avaliadorId.ToVerbatimString(true);
      s += ", ";
      s += this._avaliadoId.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._notaEstrelas);
      s += ", ";
      s += this._comentario.ToVerbatimString(true);
      s += ")";
      return s;
    }
    private static readonly WasteMeNotSpec._IAvaliacao theDefault = create(BigInteger.Zero, BigInteger.Zero, Dafny.Sequence<Dafny.Rune>.Empty, Dafny.Sequence<Dafny.Rune>.Empty, BigInteger.Zero, Dafny.Sequence<Dafny.Rune>.Empty);
    public static WasteMeNotSpec._IAvaliacao Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IAvaliacao> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IAvaliacao>(WasteMeNotSpec.Avaliacao.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IAvaliacao> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IAvaliacao create(BigInteger id, BigInteger encomendaId, Dafny.ISequence<Dafny.Rune> avaliadorId, Dafny.ISequence<Dafny.Rune> avaliadoId, BigInteger notaEstrelas, Dafny.ISequence<Dafny.Rune> comentario) {
      return new Avaliacao(id, encomendaId, avaliadorId, avaliadoId, notaEstrelas, comentario);
    }
    public static _IAvaliacao create_Avaliacao(BigInteger id, BigInteger encomendaId, Dafny.ISequence<Dafny.Rune> avaliadorId, Dafny.ISequence<Dafny.Rune> avaliadoId, BigInteger notaEstrelas, Dafny.ISequence<Dafny.Rune> comentario) {
      return create(id, encomendaId, avaliadorId, avaliadoId, notaEstrelas, comentario);
    }
    public bool is_Avaliacao { get { return true; } }
    public BigInteger dtor_id {
      get {
        return this._id;
      }
    }
    public BigInteger dtor_encomendaId {
      get {
        return this._encomendaId;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_avaliadorId {
      get {
        return this._avaliadorId;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_avaliadoId {
      get {
        return this._avaliadoId;
      }
    }
    public BigInteger dtor_notaEstrelas {
      get {
        return this._notaEstrelas;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_comentario {
      get {
        return this._comentario;
      }
    }
  }

  public interface _INegociacao {
    bool is_Negociacao { get; }
    BigInteger dtor_id { get; }
    BigInteger dtor_anuncioId { get; }
    Dafny.ISequence<Dafny.Rune> dtor_compradorId { get; }
    Dafny.ISequence<Dafny.Rune> dtor_produtorId { get; }
    BigInteger dtor_precoInicialCentimos { get; }
    BigInteger dtor_precoPropostoCentimos { get; }
    Dafny.ISequence<Dafny.Rune> dtor_ultimoProponenteId { get; }
    WasteMeNotSpec._IEstadoNegociacao dtor_estado { get; }
    _INegociacao DowncastClone();
  }
  public class Negociacao : _INegociacao {
    public readonly BigInteger _id;
    public readonly BigInteger _anuncioId;
    public readonly Dafny.ISequence<Dafny.Rune> _compradorId;
    public readonly Dafny.ISequence<Dafny.Rune> _produtorId;
    public readonly BigInteger _precoInicialCentimos;
    public readonly BigInteger _precoPropostoCentimos;
    public readonly Dafny.ISequence<Dafny.Rune> _ultimoProponenteId;
    public readonly WasteMeNotSpec._IEstadoNegociacao _estado;
    public Negociacao(BigInteger id, BigInteger anuncioId, Dafny.ISequence<Dafny.Rune> compradorId, Dafny.ISequence<Dafny.Rune> produtorId, BigInteger precoInicialCentimos, BigInteger precoPropostoCentimos, Dafny.ISequence<Dafny.Rune> ultimoProponenteId, WasteMeNotSpec._IEstadoNegociacao estado) {
      this._id = id;
      this._anuncioId = anuncioId;
      this._compradorId = compradorId;
      this._produtorId = produtorId;
      this._precoInicialCentimos = precoInicialCentimos;
      this._precoPropostoCentimos = precoPropostoCentimos;
      this._ultimoProponenteId = ultimoProponenteId;
      this._estado = estado;
    }
    public _INegociacao DowncastClone() {
      if (this is _INegociacao dt) { return dt; }
      return new Negociacao(_id, _anuncioId, _compradorId, _produtorId, _precoInicialCentimos, _precoPropostoCentimos, _ultimoProponenteId, _estado);
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.Negociacao;
      return oth != null && this._id == oth._id && this._anuncioId == oth._anuncioId && object.Equals(this._compradorId, oth._compradorId) && object.Equals(this._produtorId, oth._produtorId) && this._precoInicialCentimos == oth._precoInicialCentimos && this._precoPropostoCentimos == oth._precoPropostoCentimos && object.Equals(this._ultimoProponenteId, oth._ultimoProponenteId) && object.Equals(this._estado, oth._estado);
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._id));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._anuncioId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._compradorId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._produtorId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._precoInicialCentimos));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._precoPropostoCentimos));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._ultimoProponenteId));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._estado));
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.Negociacao.Negociacao";
      s += "(";
      s += Dafny.Helpers.ToString(this._id);
      s += ", ";
      s += Dafny.Helpers.ToString(this._anuncioId);
      s += ", ";
      s += this._compradorId.ToVerbatimString(true);
      s += ", ";
      s += this._produtorId.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._precoInicialCentimos);
      s += ", ";
      s += Dafny.Helpers.ToString(this._precoPropostoCentimos);
      s += ", ";
      s += this._ultimoProponenteId.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._estado);
      s += ")";
      return s;
    }
    private static readonly WasteMeNotSpec._INegociacao theDefault = create(BigInteger.Zero, BigInteger.Zero, Dafny.Sequence<Dafny.Rune>.Empty, Dafny.Sequence<Dafny.Rune>.Empty, BigInteger.Zero, BigInteger.Zero, Dafny.Sequence<Dafny.Rune>.Empty, WasteMeNotSpec.EstadoNegociacao.Default());
    public static WasteMeNotSpec._INegociacao Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._INegociacao> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._INegociacao>(WasteMeNotSpec.Negociacao.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._INegociacao> _TypeDescriptor() {
      return _TYPE;
    }
    public static _INegociacao create(BigInteger id, BigInteger anuncioId, Dafny.ISequence<Dafny.Rune> compradorId, Dafny.ISequence<Dafny.Rune> produtorId, BigInteger precoInicialCentimos, BigInteger precoPropostoCentimos, Dafny.ISequence<Dafny.Rune> ultimoProponenteId, WasteMeNotSpec._IEstadoNegociacao estado) {
      return new Negociacao(id, anuncioId, compradorId, produtorId, precoInicialCentimos, precoPropostoCentimos, ultimoProponenteId, estado);
    }
    public static _INegociacao create_Negociacao(BigInteger id, BigInteger anuncioId, Dafny.ISequence<Dafny.Rune> compradorId, Dafny.ISequence<Dafny.Rune> produtorId, BigInteger precoInicialCentimos, BigInteger precoPropostoCentimos, Dafny.ISequence<Dafny.Rune> ultimoProponenteId, WasteMeNotSpec._IEstadoNegociacao estado) {
      return create(id, anuncioId, compradorId, produtorId, precoInicialCentimos, precoPropostoCentimos, ultimoProponenteId, estado);
    }
    public bool is_Negociacao { get { return true; } }
    public BigInteger dtor_id {
      get {
        return this._id;
      }
    }
    public BigInteger dtor_anuncioId {
      get {
        return this._anuncioId;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_compradorId {
      get {
        return this._compradorId;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_produtorId {
      get {
        return this._produtorId;
      }
    }
    public BigInteger dtor_precoInicialCentimos {
      get {
        return this._precoInicialCentimos;
      }
    }
    public BigInteger dtor_precoPropostoCentimos {
      get {
        return this._precoPropostoCentimos;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_ultimoProponenteId {
      get {
        return this._ultimoProponenteId;
      }
    }
    public WasteMeNotSpec._IEstadoNegociacao dtor_estado {
      get {
        return this._estado;
      }
    }
  }

  public interface _IErroAnuncio {
    bool is_SemErro { get; }
    bool is_SessaoNaoIniciada { get; }
    bool is_UtilizadorNaoProdutor { get; }
    bool is_ContaSuspensa { get; }
    bool is_FotografiaSemUtilidade { get; }
    bool is_ProdutoInvalido { get; }
    bool is_QuantidadeInvalida { get; }
    bool is_PrecoInvalido { get; }
    bool is_LocalRecolhaInvalido { get; }
    bool is_TaxaEntregaInvalida { get; }
    bool is_DataLimiteInvalida { get; }
    bool is_RascunhoIncompleto { get; }
    bool is_AnuncioInexistente { get; }
    bool is_NaoEProprietario { get; }
    bool is_EstadoAnuncioInvalido { get; }
    bool is_RascunhoExpirado { get; }
    bool is_EncomendasAtivasExistentes { get; }
    _IErroAnuncio DowncastClone();
  }
  public abstract class ErroAnuncio : _IErroAnuncio {
    public ErroAnuncio() {
    }
    private static readonly WasteMeNotSpec._IErroAnuncio theDefault = create_SemErro();
    public static WasteMeNotSpec._IErroAnuncio Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IErroAnuncio> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IErroAnuncio>(WasteMeNotSpec.ErroAnuncio.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IErroAnuncio> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IErroAnuncio create_SemErro() {
      return new ErroAnuncio_SemErro();
    }
    public static _IErroAnuncio create_SessaoNaoIniciada() {
      return new ErroAnuncio_SessaoNaoIniciada();
    }
    public static _IErroAnuncio create_UtilizadorNaoProdutor() {
      return new ErroAnuncio_UtilizadorNaoProdutor();
    }
    public static _IErroAnuncio create_ContaSuspensa() {
      return new ErroAnuncio_ContaSuspensa();
    }
    public static _IErroAnuncio create_FotografiaSemUtilidade() {
      return new ErroAnuncio_FotografiaSemUtilidade();
    }
    public static _IErroAnuncio create_ProdutoInvalido() {
      return new ErroAnuncio_ProdutoInvalido();
    }
    public static _IErroAnuncio create_QuantidadeInvalida() {
      return new ErroAnuncio_QuantidadeInvalida();
    }
    public static _IErroAnuncio create_PrecoInvalido() {
      return new ErroAnuncio_PrecoInvalido();
    }
    public static _IErroAnuncio create_LocalRecolhaInvalido() {
      return new ErroAnuncio_LocalRecolhaInvalido();
    }
    public static _IErroAnuncio create_TaxaEntregaInvalida() {
      return new ErroAnuncio_TaxaEntregaInvalida();
    }
    public static _IErroAnuncio create_DataLimiteInvalida() {
      return new ErroAnuncio_DataLimiteInvalida();
    }
    public static _IErroAnuncio create_RascunhoIncompleto() {
      return new ErroAnuncio_RascunhoIncompleto();
    }
    public static _IErroAnuncio create_AnuncioInexistente() {
      return new ErroAnuncio_AnuncioInexistente();
    }
    public static _IErroAnuncio create_NaoEProprietario() {
      return new ErroAnuncio_NaoEProprietario();
    }
    public static _IErroAnuncio create_EstadoAnuncioInvalido() {
      return new ErroAnuncio_EstadoAnuncioInvalido();
    }
    public static _IErroAnuncio create_RascunhoExpirado() {
      return new ErroAnuncio_RascunhoExpirado();
    }
    public static _IErroAnuncio create_EncomendasAtivasExistentes() {
      return new ErroAnuncio_EncomendasAtivasExistentes();
    }
    public bool is_SemErro { get { return this is ErroAnuncio_SemErro; } }
    public bool is_SessaoNaoIniciada { get { return this is ErroAnuncio_SessaoNaoIniciada; } }
    public bool is_UtilizadorNaoProdutor { get { return this is ErroAnuncio_UtilizadorNaoProdutor; } }
    public bool is_ContaSuspensa { get { return this is ErroAnuncio_ContaSuspensa; } }
    public bool is_FotografiaSemUtilidade { get { return this is ErroAnuncio_FotografiaSemUtilidade; } }
    public bool is_ProdutoInvalido { get { return this is ErroAnuncio_ProdutoInvalido; } }
    public bool is_QuantidadeInvalida { get { return this is ErroAnuncio_QuantidadeInvalida; } }
    public bool is_PrecoInvalido { get { return this is ErroAnuncio_PrecoInvalido; } }
    public bool is_LocalRecolhaInvalido { get { return this is ErroAnuncio_LocalRecolhaInvalido; } }
    public bool is_TaxaEntregaInvalida { get { return this is ErroAnuncio_TaxaEntregaInvalida; } }
    public bool is_DataLimiteInvalida { get { return this is ErroAnuncio_DataLimiteInvalida; } }
    public bool is_RascunhoIncompleto { get { return this is ErroAnuncio_RascunhoIncompleto; } }
    public bool is_AnuncioInexistente { get { return this is ErroAnuncio_AnuncioInexistente; } }
    public bool is_NaoEProprietario { get { return this is ErroAnuncio_NaoEProprietario; } }
    public bool is_EstadoAnuncioInvalido { get { return this is ErroAnuncio_EstadoAnuncioInvalido; } }
    public bool is_RascunhoExpirado { get { return this is ErroAnuncio_RascunhoExpirado; } }
    public bool is_EncomendasAtivasExistentes { get { return this is ErroAnuncio_EncomendasAtivasExistentes; } }
    public static System.Collections.Generic.IEnumerable<_IErroAnuncio> AllSingletonConstructors {
      get {
        yield return ErroAnuncio.create_SemErro();
        yield return ErroAnuncio.create_SessaoNaoIniciada();
        yield return ErroAnuncio.create_UtilizadorNaoProdutor();
        yield return ErroAnuncio.create_ContaSuspensa();
        yield return ErroAnuncio.create_FotografiaSemUtilidade();
        yield return ErroAnuncio.create_ProdutoInvalido();
        yield return ErroAnuncio.create_QuantidadeInvalida();
        yield return ErroAnuncio.create_PrecoInvalido();
        yield return ErroAnuncio.create_LocalRecolhaInvalido();
        yield return ErroAnuncio.create_TaxaEntregaInvalida();
        yield return ErroAnuncio.create_DataLimiteInvalida();
        yield return ErroAnuncio.create_RascunhoIncompleto();
        yield return ErroAnuncio.create_AnuncioInexistente();
        yield return ErroAnuncio.create_NaoEProprietario();
        yield return ErroAnuncio.create_EstadoAnuncioInvalido();
        yield return ErroAnuncio.create_RascunhoExpirado();
        yield return ErroAnuncio.create_EncomendasAtivasExistentes();
      }
    }
    public abstract _IErroAnuncio DowncastClone();
  }
  public class ErroAnuncio_SemErro : ErroAnuncio {
    public ErroAnuncio_SemErro() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_SemErro();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_SemErro;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.SemErro";
      return s;
    }
  }
  public class ErroAnuncio_SessaoNaoIniciada : ErroAnuncio {
    public ErroAnuncio_SessaoNaoIniciada() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_SessaoNaoIniciada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_SessaoNaoIniciada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.SessaoNaoIniciada";
      return s;
    }
  }
  public class ErroAnuncio_UtilizadorNaoProdutor : ErroAnuncio {
    public ErroAnuncio_UtilizadorNaoProdutor() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_UtilizadorNaoProdutor();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_UtilizadorNaoProdutor;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.UtilizadorNaoProdutor";
      return s;
    }
  }
  public class ErroAnuncio_ContaSuspensa : ErroAnuncio {
    public ErroAnuncio_ContaSuspensa() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_ContaSuspensa();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_ContaSuspensa;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 3;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.ContaSuspensa";
      return s;
    }
  }
  public class ErroAnuncio_FotografiaSemUtilidade : ErroAnuncio {
    public ErroAnuncio_FotografiaSemUtilidade() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_FotografiaSemUtilidade();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_FotografiaSemUtilidade;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 4;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.FotografiaSemUtilidade";
      return s;
    }
  }
  public class ErroAnuncio_ProdutoInvalido : ErroAnuncio {
    public ErroAnuncio_ProdutoInvalido() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_ProdutoInvalido();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_ProdutoInvalido;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 5;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.ProdutoInvalido";
      return s;
    }
  }
  public class ErroAnuncio_QuantidadeInvalida : ErroAnuncio {
    public ErroAnuncio_QuantidadeInvalida() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_QuantidadeInvalida();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_QuantidadeInvalida;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 6;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.QuantidadeInvalida";
      return s;
    }
  }
  public class ErroAnuncio_PrecoInvalido : ErroAnuncio {
    public ErroAnuncio_PrecoInvalido() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_PrecoInvalido();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_PrecoInvalido;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 7;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.PrecoInvalido";
      return s;
    }
  }
  public class ErroAnuncio_LocalRecolhaInvalido : ErroAnuncio {
    public ErroAnuncio_LocalRecolhaInvalido() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_LocalRecolhaInvalido();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_LocalRecolhaInvalido;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 8;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.LocalRecolhaInvalido";
      return s;
    }
  }
  public class ErroAnuncio_TaxaEntregaInvalida : ErroAnuncio {
    public ErroAnuncio_TaxaEntregaInvalida() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_TaxaEntregaInvalida();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_TaxaEntregaInvalida;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 9;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.TaxaEntregaInvalida";
      return s;
    }
  }
  public class ErroAnuncio_DataLimiteInvalida : ErroAnuncio {
    public ErroAnuncio_DataLimiteInvalida() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_DataLimiteInvalida();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_DataLimiteInvalida;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 10;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.DataLimiteInvalida";
      return s;
    }
  }
  public class ErroAnuncio_RascunhoIncompleto : ErroAnuncio {
    public ErroAnuncio_RascunhoIncompleto() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_RascunhoIncompleto();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_RascunhoIncompleto;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 11;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.RascunhoIncompleto";
      return s;
    }
  }
  public class ErroAnuncio_AnuncioInexistente : ErroAnuncio {
    public ErroAnuncio_AnuncioInexistente() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_AnuncioInexistente();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_AnuncioInexistente;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 12;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.AnuncioInexistente";
      return s;
    }
  }
  public class ErroAnuncio_NaoEProprietario : ErroAnuncio {
    public ErroAnuncio_NaoEProprietario() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_NaoEProprietario();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_NaoEProprietario;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 13;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.NaoEProprietario";
      return s;
    }
  }
  public class ErroAnuncio_EstadoAnuncioInvalido : ErroAnuncio {
    public ErroAnuncio_EstadoAnuncioInvalido() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_EstadoAnuncioInvalido();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_EstadoAnuncioInvalido;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 14;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.EstadoAnuncioInvalido";
      return s;
    }
  }
  public class ErroAnuncio_RascunhoExpirado : ErroAnuncio {
    public ErroAnuncio_RascunhoExpirado() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_RascunhoExpirado();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_RascunhoExpirado;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 15;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.RascunhoExpirado";
      return s;
    }
  }
  public class ErroAnuncio_EncomendasAtivasExistentes : ErroAnuncio {
    public ErroAnuncio_EncomendasAtivasExistentes() : base() {
    }
    public override _IErroAnuncio DowncastClone() {
      if (this is _IErroAnuncio dt) { return dt; }
      return new ErroAnuncio_EncomendasAtivasExistentes();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAnuncio_EncomendasAtivasExistentes;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 16;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAnuncio.EncomendasAtivasExistentes";
      return s;
    }
  }

  public interface _IErroAvaliacao {
    bool is_AvOk { get; }
    bool is_AvSessaoNaoIniciada { get; }
    bool is_AvEncomendaInexistente { get; }
    bool is_AvEncomendaNaoEntregue { get; }
    bool is_AvNaoParticipante { get; }
    bool is_AvAutoAvaliacao { get; }
    bool is_AvNotaInvalida { get; }
    bool is_AvDuplicada { get; }
    _IErroAvaliacao DowncastClone();
  }
  public abstract class ErroAvaliacao : _IErroAvaliacao {
    public ErroAvaliacao() {
    }
    private static readonly WasteMeNotSpec._IErroAvaliacao theDefault = create_AvOk();
    public static WasteMeNotSpec._IErroAvaliacao Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IErroAvaliacao> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IErroAvaliacao>(WasteMeNotSpec.ErroAvaliacao.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IErroAvaliacao> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IErroAvaliacao create_AvOk() {
      return new ErroAvaliacao_AvOk();
    }
    public static _IErroAvaliacao create_AvSessaoNaoIniciada() {
      return new ErroAvaliacao_AvSessaoNaoIniciada();
    }
    public static _IErroAvaliacao create_AvEncomendaInexistente() {
      return new ErroAvaliacao_AvEncomendaInexistente();
    }
    public static _IErroAvaliacao create_AvEncomendaNaoEntregue() {
      return new ErroAvaliacao_AvEncomendaNaoEntregue();
    }
    public static _IErroAvaliacao create_AvNaoParticipante() {
      return new ErroAvaliacao_AvNaoParticipante();
    }
    public static _IErroAvaliacao create_AvAutoAvaliacao() {
      return new ErroAvaliacao_AvAutoAvaliacao();
    }
    public static _IErroAvaliacao create_AvNotaInvalida() {
      return new ErroAvaliacao_AvNotaInvalida();
    }
    public static _IErroAvaliacao create_AvDuplicada() {
      return new ErroAvaliacao_AvDuplicada();
    }
    public bool is_AvOk { get { return this is ErroAvaliacao_AvOk; } }
    public bool is_AvSessaoNaoIniciada { get { return this is ErroAvaliacao_AvSessaoNaoIniciada; } }
    public bool is_AvEncomendaInexistente { get { return this is ErroAvaliacao_AvEncomendaInexistente; } }
    public bool is_AvEncomendaNaoEntregue { get { return this is ErroAvaliacao_AvEncomendaNaoEntregue; } }
    public bool is_AvNaoParticipante { get { return this is ErroAvaliacao_AvNaoParticipante; } }
    public bool is_AvAutoAvaliacao { get { return this is ErroAvaliacao_AvAutoAvaliacao; } }
    public bool is_AvNotaInvalida { get { return this is ErroAvaliacao_AvNotaInvalida; } }
    public bool is_AvDuplicada { get { return this is ErroAvaliacao_AvDuplicada; } }
    public static System.Collections.Generic.IEnumerable<_IErroAvaliacao> AllSingletonConstructors {
      get {
        yield return ErroAvaliacao.create_AvOk();
        yield return ErroAvaliacao.create_AvSessaoNaoIniciada();
        yield return ErroAvaliacao.create_AvEncomendaInexistente();
        yield return ErroAvaliacao.create_AvEncomendaNaoEntregue();
        yield return ErroAvaliacao.create_AvNaoParticipante();
        yield return ErroAvaliacao.create_AvAutoAvaliacao();
        yield return ErroAvaliacao.create_AvNotaInvalida();
        yield return ErroAvaliacao.create_AvDuplicada();
      }
    }
    public abstract _IErroAvaliacao DowncastClone();
  }
  public class ErroAvaliacao_AvOk : ErroAvaliacao {
    public ErroAvaliacao_AvOk() : base() {
    }
    public override _IErroAvaliacao DowncastClone() {
      if (this is _IErroAvaliacao dt) { return dt; }
      return new ErroAvaliacao_AvOk();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAvaliacao_AvOk;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAvaliacao.AvOk";
      return s;
    }
  }
  public class ErroAvaliacao_AvSessaoNaoIniciada : ErroAvaliacao {
    public ErroAvaliacao_AvSessaoNaoIniciada() : base() {
    }
    public override _IErroAvaliacao DowncastClone() {
      if (this is _IErroAvaliacao dt) { return dt; }
      return new ErroAvaliacao_AvSessaoNaoIniciada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAvaliacao_AvSessaoNaoIniciada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAvaliacao.AvSessaoNaoIniciada";
      return s;
    }
  }
  public class ErroAvaliacao_AvEncomendaInexistente : ErroAvaliacao {
    public ErroAvaliacao_AvEncomendaInexistente() : base() {
    }
    public override _IErroAvaliacao DowncastClone() {
      if (this is _IErroAvaliacao dt) { return dt; }
      return new ErroAvaliacao_AvEncomendaInexistente();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAvaliacao_AvEncomendaInexistente;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAvaliacao.AvEncomendaInexistente";
      return s;
    }
  }
  public class ErroAvaliacao_AvEncomendaNaoEntregue : ErroAvaliacao {
    public ErroAvaliacao_AvEncomendaNaoEntregue() : base() {
    }
    public override _IErroAvaliacao DowncastClone() {
      if (this is _IErroAvaliacao dt) { return dt; }
      return new ErroAvaliacao_AvEncomendaNaoEntregue();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAvaliacao_AvEncomendaNaoEntregue;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 3;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAvaliacao.AvEncomendaNaoEntregue";
      return s;
    }
  }
  public class ErroAvaliacao_AvNaoParticipante : ErroAvaliacao {
    public ErroAvaliacao_AvNaoParticipante() : base() {
    }
    public override _IErroAvaliacao DowncastClone() {
      if (this is _IErroAvaliacao dt) { return dt; }
      return new ErroAvaliacao_AvNaoParticipante();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAvaliacao_AvNaoParticipante;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 4;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAvaliacao.AvNaoParticipante";
      return s;
    }
  }
  public class ErroAvaliacao_AvAutoAvaliacao : ErroAvaliacao {
    public ErroAvaliacao_AvAutoAvaliacao() : base() {
    }
    public override _IErroAvaliacao DowncastClone() {
      if (this is _IErroAvaliacao dt) { return dt; }
      return new ErroAvaliacao_AvAutoAvaliacao();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAvaliacao_AvAutoAvaliacao;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 5;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAvaliacao.AvAutoAvaliacao";
      return s;
    }
  }
  public class ErroAvaliacao_AvNotaInvalida : ErroAvaliacao {
    public ErroAvaliacao_AvNotaInvalida() : base() {
    }
    public override _IErroAvaliacao DowncastClone() {
      if (this is _IErroAvaliacao dt) { return dt; }
      return new ErroAvaliacao_AvNotaInvalida();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAvaliacao_AvNotaInvalida;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 6;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAvaliacao.AvNotaInvalida";
      return s;
    }
  }
  public class ErroAvaliacao_AvDuplicada : ErroAvaliacao {
    public ErroAvaliacao_AvDuplicada() : base() {
    }
    public override _IErroAvaliacao DowncastClone() {
      if (this is _IErroAvaliacao dt) { return dt; }
      return new ErroAvaliacao_AvDuplicada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroAvaliacao_AvDuplicada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 7;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroAvaliacao.AvDuplicada";
      return s;
    }
  }

  public interface _IErroNegociacao {
    bool is_NgOk { get; }
    bool is_NgSessaoNaoIniciada { get; }
    bool is_NgUtilizadorNaoComprador { get; }
    bool is_NgUtilizadorNaoProdutor { get; }
    bool is_NgAnuncioInexistente { get; }
    bool is_NgAnuncioIndisponivel { get; }
    bool is_NgPrecoInvalido { get; }
    bool is_NgPrecoIgualAoAnuncio { get; }
    bool is_NgJaExisteNegociacaoAberta { get; }
    bool is_NgNegociacaoInexistente { get; }
    bool is_NgNegociacaoFechada { get; }
    bool is_NgNaoParticipante { get; }
    bool is_NgNaoEOTurno { get; }
    bool is_NgPrecoIgualAoAtual { get; }
    bool is_NgNegociacaoNaoAceite { get; }
    bool is_NgQuantidadeInvalida { get; }
    bool is_NgStockInsuficiente { get; }
    _IErroNegociacao DowncastClone();
  }
  public abstract class ErroNegociacao : _IErroNegociacao {
    public ErroNegociacao() {
    }
    private static readonly WasteMeNotSpec._IErroNegociacao theDefault = create_NgOk();
    public static WasteMeNotSpec._IErroNegociacao Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<WasteMeNotSpec._IErroNegociacao> _TYPE = new Dafny.TypeDescriptor<WasteMeNotSpec._IErroNegociacao>(WasteMeNotSpec.ErroNegociacao.Default());
    public static Dafny.TypeDescriptor<WasteMeNotSpec._IErroNegociacao> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IErroNegociacao create_NgOk() {
      return new ErroNegociacao_NgOk();
    }
    public static _IErroNegociacao create_NgSessaoNaoIniciada() {
      return new ErroNegociacao_NgSessaoNaoIniciada();
    }
    public static _IErroNegociacao create_NgUtilizadorNaoComprador() {
      return new ErroNegociacao_NgUtilizadorNaoComprador();
    }
    public static _IErroNegociacao create_NgUtilizadorNaoProdutor() {
      return new ErroNegociacao_NgUtilizadorNaoProdutor();
    }
    public static _IErroNegociacao create_NgAnuncioInexistente() {
      return new ErroNegociacao_NgAnuncioInexistente();
    }
    public static _IErroNegociacao create_NgAnuncioIndisponivel() {
      return new ErroNegociacao_NgAnuncioIndisponivel();
    }
    public static _IErroNegociacao create_NgPrecoInvalido() {
      return new ErroNegociacao_NgPrecoInvalido();
    }
    public static _IErroNegociacao create_NgPrecoIgualAoAnuncio() {
      return new ErroNegociacao_NgPrecoIgualAoAnuncio();
    }
    public static _IErroNegociacao create_NgJaExisteNegociacaoAberta() {
      return new ErroNegociacao_NgJaExisteNegociacaoAberta();
    }
    public static _IErroNegociacao create_NgNegociacaoInexistente() {
      return new ErroNegociacao_NgNegociacaoInexistente();
    }
    public static _IErroNegociacao create_NgNegociacaoFechada() {
      return new ErroNegociacao_NgNegociacaoFechada();
    }
    public static _IErroNegociacao create_NgNaoParticipante() {
      return new ErroNegociacao_NgNaoParticipante();
    }
    public static _IErroNegociacao create_NgNaoEOTurno() {
      return new ErroNegociacao_NgNaoEOTurno();
    }
    public static _IErroNegociacao create_NgPrecoIgualAoAtual() {
      return new ErroNegociacao_NgPrecoIgualAoAtual();
    }
    public static _IErroNegociacao create_NgNegociacaoNaoAceite() {
      return new ErroNegociacao_NgNegociacaoNaoAceite();
    }
    public static _IErroNegociacao create_NgQuantidadeInvalida() {
      return new ErroNegociacao_NgQuantidadeInvalida();
    }
    public static _IErroNegociacao create_NgStockInsuficiente() {
      return new ErroNegociacao_NgStockInsuficiente();
    }
    public bool is_NgOk { get { return this is ErroNegociacao_NgOk; } }
    public bool is_NgSessaoNaoIniciada { get { return this is ErroNegociacao_NgSessaoNaoIniciada; } }
    public bool is_NgUtilizadorNaoComprador { get { return this is ErroNegociacao_NgUtilizadorNaoComprador; } }
    public bool is_NgUtilizadorNaoProdutor { get { return this is ErroNegociacao_NgUtilizadorNaoProdutor; } }
    public bool is_NgAnuncioInexistente { get { return this is ErroNegociacao_NgAnuncioInexistente; } }
    public bool is_NgAnuncioIndisponivel { get { return this is ErroNegociacao_NgAnuncioIndisponivel; } }
    public bool is_NgPrecoInvalido { get { return this is ErroNegociacao_NgPrecoInvalido; } }
    public bool is_NgPrecoIgualAoAnuncio { get { return this is ErroNegociacao_NgPrecoIgualAoAnuncio; } }
    public bool is_NgJaExisteNegociacaoAberta { get { return this is ErroNegociacao_NgJaExisteNegociacaoAberta; } }
    public bool is_NgNegociacaoInexistente { get { return this is ErroNegociacao_NgNegociacaoInexistente; } }
    public bool is_NgNegociacaoFechada { get { return this is ErroNegociacao_NgNegociacaoFechada; } }
    public bool is_NgNaoParticipante { get { return this is ErroNegociacao_NgNaoParticipante; } }
    public bool is_NgNaoEOTurno { get { return this is ErroNegociacao_NgNaoEOTurno; } }
    public bool is_NgPrecoIgualAoAtual { get { return this is ErroNegociacao_NgPrecoIgualAoAtual; } }
    public bool is_NgNegociacaoNaoAceite { get { return this is ErroNegociacao_NgNegociacaoNaoAceite; } }
    public bool is_NgQuantidadeInvalida { get { return this is ErroNegociacao_NgQuantidadeInvalida; } }
    public bool is_NgStockInsuficiente { get { return this is ErroNegociacao_NgStockInsuficiente; } }
    public static System.Collections.Generic.IEnumerable<_IErroNegociacao> AllSingletonConstructors {
      get {
        yield return ErroNegociacao.create_NgOk();
        yield return ErroNegociacao.create_NgSessaoNaoIniciada();
        yield return ErroNegociacao.create_NgUtilizadorNaoComprador();
        yield return ErroNegociacao.create_NgUtilizadorNaoProdutor();
        yield return ErroNegociacao.create_NgAnuncioInexistente();
        yield return ErroNegociacao.create_NgAnuncioIndisponivel();
        yield return ErroNegociacao.create_NgPrecoInvalido();
        yield return ErroNegociacao.create_NgPrecoIgualAoAnuncio();
        yield return ErroNegociacao.create_NgJaExisteNegociacaoAberta();
        yield return ErroNegociacao.create_NgNegociacaoInexistente();
        yield return ErroNegociacao.create_NgNegociacaoFechada();
        yield return ErroNegociacao.create_NgNaoParticipante();
        yield return ErroNegociacao.create_NgNaoEOTurno();
        yield return ErroNegociacao.create_NgPrecoIgualAoAtual();
        yield return ErroNegociacao.create_NgNegociacaoNaoAceite();
        yield return ErroNegociacao.create_NgQuantidadeInvalida();
        yield return ErroNegociacao.create_NgStockInsuficiente();
      }
    }
    public abstract _IErroNegociacao DowncastClone();
  }
  public class ErroNegociacao_NgOk : ErroNegociacao {
    public ErroNegociacao_NgOk() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgOk();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgOk;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgOk";
      return s;
    }
  }
  public class ErroNegociacao_NgSessaoNaoIniciada : ErroNegociacao {
    public ErroNegociacao_NgSessaoNaoIniciada() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgSessaoNaoIniciada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgSessaoNaoIniciada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgSessaoNaoIniciada";
      return s;
    }
  }
  public class ErroNegociacao_NgUtilizadorNaoComprador : ErroNegociacao {
    public ErroNegociacao_NgUtilizadorNaoComprador() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgUtilizadorNaoComprador();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgUtilizadorNaoComprador;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgUtilizadorNaoComprador";
      return s;
    }
  }
  public class ErroNegociacao_NgUtilizadorNaoProdutor : ErroNegociacao {
    public ErroNegociacao_NgUtilizadorNaoProdutor() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgUtilizadorNaoProdutor();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgUtilizadorNaoProdutor;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 3;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgUtilizadorNaoProdutor";
      return s;
    }
  }
  public class ErroNegociacao_NgAnuncioInexistente : ErroNegociacao {
    public ErroNegociacao_NgAnuncioInexistente() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgAnuncioInexistente();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgAnuncioInexistente;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 4;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgAnuncioInexistente";
      return s;
    }
  }
  public class ErroNegociacao_NgAnuncioIndisponivel : ErroNegociacao {
    public ErroNegociacao_NgAnuncioIndisponivel() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgAnuncioIndisponivel();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgAnuncioIndisponivel;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 5;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgAnuncioIndisponivel";
      return s;
    }
  }
  public class ErroNegociacao_NgPrecoInvalido : ErroNegociacao {
    public ErroNegociacao_NgPrecoInvalido() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgPrecoInvalido();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgPrecoInvalido;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 6;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgPrecoInvalido";
      return s;
    }
  }
  public class ErroNegociacao_NgPrecoIgualAoAnuncio : ErroNegociacao {
    public ErroNegociacao_NgPrecoIgualAoAnuncio() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgPrecoIgualAoAnuncio();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgPrecoIgualAoAnuncio;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 7;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgPrecoIgualAoAnuncio";
      return s;
    }
  }
  public class ErroNegociacao_NgJaExisteNegociacaoAberta : ErroNegociacao {
    public ErroNegociacao_NgJaExisteNegociacaoAberta() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgJaExisteNegociacaoAberta();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgJaExisteNegociacaoAberta;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 8;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgJaExisteNegociacaoAberta";
      return s;
    }
  }
  public class ErroNegociacao_NgNegociacaoInexistente : ErroNegociacao {
    public ErroNegociacao_NgNegociacaoInexistente() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgNegociacaoInexistente();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgNegociacaoInexistente;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 9;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgNegociacaoInexistente";
      return s;
    }
  }
  public class ErroNegociacao_NgNegociacaoFechada : ErroNegociacao {
    public ErroNegociacao_NgNegociacaoFechada() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgNegociacaoFechada();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgNegociacaoFechada;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 10;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgNegociacaoFechada";
      return s;
    }
  }
  public class ErroNegociacao_NgNaoParticipante : ErroNegociacao {
    public ErroNegociacao_NgNaoParticipante() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgNaoParticipante();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgNaoParticipante;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 11;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgNaoParticipante";
      return s;
    }
  }
  public class ErroNegociacao_NgNaoEOTurno : ErroNegociacao {
    public ErroNegociacao_NgNaoEOTurno() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgNaoEOTurno();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgNaoEOTurno;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 12;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgNaoEOTurno";
      return s;
    }
  }
  public class ErroNegociacao_NgPrecoIgualAoAtual : ErroNegociacao {
    public ErroNegociacao_NgPrecoIgualAoAtual() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgPrecoIgualAoAtual();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgPrecoIgualAoAtual;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 13;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgPrecoIgualAoAtual";
      return s;
    }
  }
  public class ErroNegociacao_NgNegociacaoNaoAceite : ErroNegociacao {
    public ErroNegociacao_NgNegociacaoNaoAceite() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgNegociacaoNaoAceite();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgNegociacaoNaoAceite;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 14;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgNegociacaoNaoAceite";
      return s;
    }
  }
  public class ErroNegociacao_NgQuantidadeInvalida : ErroNegociacao {
    public ErroNegociacao_NgQuantidadeInvalida() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgQuantidadeInvalida();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgQuantidadeInvalida;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 15;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgQuantidadeInvalida";
      return s;
    }
  }
  public class ErroNegociacao_NgStockInsuficiente : ErroNegociacao {
    public ErroNegociacao_NgStockInsuficiente() : base() {
    }
    public override _IErroNegociacao DowncastClone() {
      if (this is _IErroNegociacao dt) { return dt; }
      return new ErroNegociacao_NgStockInsuficiente();
    }
    public override bool Equals(object other) {
      var oth = other as WasteMeNotSpec.ErroNegociacao_NgStockInsuficiente;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 16;
      return (int) hash;
    }
    public override string ToString() {
      string s = "WasteMeNotSpec.ErroNegociacao.NgStockInsuficiente";
      return s;
    }
  }

  public partial class WasteMeNot {
    public WasteMeNot() {
      this.relogioAtual = BigInteger.Zero;
      this.proximoAnuncioId = BigInteger.Zero;
      this.proximaEncomendaId = BigInteger.Zero;
      this.proximaAvaliacaoId = BigInteger.Zero;
      this.proximaNegociacaoId = BigInteger.Zero;
      this.utilizadores = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Empty;
      this.sessoesAtivas = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      this.anuncios = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Empty;
      this.ordemAnuncios = Dafny.Sequence<BigInteger>.Empty;
      this.rascunhos = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Empty;
      this.encomendas = Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Empty;
      this.avaliacoes = Dafny.Map<BigInteger, WasteMeNotSpec._IAvaliacao>.Empty;
      this.negociacoes = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Empty;
    }
    public BigInteger relogioAtual {get; set;}
    public BigInteger proximoAnuncioId {get; set;}
    public BigInteger proximaEncomendaId {get; set;}
    public BigInteger proximaAvaliacaoId {get; set;}
    public BigInteger proximaNegociacaoId {get; set;}
    public Dafny.IMap<Dafny.ISequence<Dafny.Rune>,WasteMeNotSpec._IUtilizador> utilizadores {get; set;}
    public Dafny.ISet<Dafny.ISequence<Dafny.Rune>> sessoesAtivas {get; set;}
    public Dafny.IMap<BigInteger,WasteMeNotSpec._IAnuncio> anuncios {get; set;}
    public Dafny.ISequence<BigInteger> ordemAnuncios {get; set;}
    public Dafny.IMap<Dafny.ISequence<Dafny.Rune>,WasteMeNotSpec._IRascunhoAnuncio> rascunhos {get; set;}
    public Dafny.IMap<BigInteger,WasteMeNotSpec._IEncomenda> encomendas {get; set;}
    public Dafny.IMap<BigInteger,WasteMeNotSpec._IAvaliacao> avaliacoes {get; set;}
    public Dafny.IMap<BigInteger,WasteMeNotSpec._INegociacao> negociacoes {get; set;}
    public bool ProdutorAutenticado(Dafny.ISequence<Dafny.Rune> uid) {
      return ((((this.utilizadores).Contains(uid)) && ((this.sessoesAtivas).Contains(uid))) && (object.Equals((Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(this.utilizadores,uid)).dtor_estadoConta, WasteMeNotSpec.EstadoConta.create_Ativa()))) && (object.Equals((Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(this.utilizadores,uid)).dtor_papel, WasteMeNotSpec.Papel.create_Produtor()));
    }
    public bool TemEncomendasAtivas(BigInteger aid) {
      return Dafny.Helpers.Id<Func<BigInteger, bool>>((_0_aid) => Dafny.Helpers.Quantifier<BigInteger>((this.encomendas).Keys.Elements, false, (((_exists_var_0) => {
        BigInteger _1_eid = (BigInteger)_exists_var_0;
        return (((this.encomendas).Contains(_1_eid)) && (((Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Select(this.encomendas,_1_eid)).dtor_anuncioId) == (_0_aid))) && (WasteMeNotSpec.__default.EncomendaAtiva(Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Select(this.encomendas,_1_eid)));
      }))))(aid);
    }
    public void __ctor(BigInteger horaInicial)
    {
      (this).relogioAtual = horaInicial;
      (this).proximoAnuncioId = BigInteger.Zero;
      (this).proximaEncomendaId = BigInteger.Zero;
      (this).proximaAvaliacaoId = BigInteger.Zero;
      (this).proximaNegociacaoId = BigInteger.Zero;
      (this).utilizadores = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.FromElements();
      (this).sessoesAtivas = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
      (this).anuncios = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.FromElements();
      (this).ordemAnuncios = Dafny.Sequence<BigInteger>.FromElements();
      (this).rascunhos = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.FromElements();
      (this).encomendas = Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.FromElements();
      (this).avaliacoes = Dafny.Map<BigInteger, WasteMeNotSpec._IAvaliacao>.FromElements();
      (this).negociacoes = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.FromElements();
    }
    public void RegistarUtilizador(Dafny.ISequence<Dafny.Rune> uid, Dafny.ISequence<Dafny.Rune> nome, WasteMeNotSpec._IPapel papel, Dafny.ISequence<Dafny.Rune> localQuinta)
    {
      (this).utilizadores = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Update(this.utilizadores, uid, WasteMeNotSpec.Utilizador.create(uid, nome, papel, WasteMeNotSpec.EstadoConta.create_Ativa(), localQuinta, BigInteger.Zero, BigInteger.Zero));
    }
    public void IniciarSessao(Dafny.ISequence<Dafny.Rune> uid)
    {
      (this).sessoesAtivas = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(this.sessoesAtivas, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(uid));
    }
    public void TerminarSessao(Dafny.ISequence<Dafny.Rune> uid)
    {
      (this).sessoesAtivas = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(this.sessoesAtivas, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(uid));
    }
    public BigInteger CriarEncomendaPendente(Dafny.ISequence<Dafny.Rune> compradorId, BigInteger anuncioId, BigInteger qtdKg, BigInteger precoAcordado)
    {
      BigInteger eid = BigInteger.Zero;
      WasteMeNotSpec._IAnuncio _0_a;
      _0_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,anuncioId);
      eid = this.proximaEncomendaId;
      (this).proximaEncomendaId = (this.proximaEncomendaId) + (BigInteger.One);
      WasteMeNotSpec._IAnuncio _1_novoAnuncio;
      WasteMeNotSpec._IAnuncio _2_dt__update__tmp_h1 = _0_a;
      BigInteger _3_dt__update_hqtdDisponivelKg_h1 = ((_0_a).dtor_qtdDisponivelKg) - (qtdKg);
      _1_novoAnuncio = WasteMeNotSpec.Anuncio.create((_2_dt__update__tmp_h1).dtor_id, (_2_dt__update__tmp_h1).dtor_produtorId, (_2_dt__update__tmp_h1).dtor_temFoto, (_2_dt__update__tmp_h1).dtor_produto, (_2_dt__update__tmp_h1).dtor_quantidadeInicialKg, _3_dt__update_hqtdDisponivelKg_h1, (_2_dt__update__tmp_h1).dtor_precoCentimos, (_2_dt__update__tmp_h1).dtor_localRecolhaPublico, (_2_dt__update__tmp_h1).dtor_modoRecolha, (_2_dt__update__tmp_h1).dtor_permiteEntrega, (_2_dt__update__tmp_h1).dtor_taxaEntregaCentimos, (_2_dt__update__tmp_h1).dtor_disponivelAte, (_2_dt__update__tmp_h1).dtor_estado);
      (this).anuncios = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Update(this.anuncios, anuncioId, _1_novoAnuncio);
      (this).encomendas = Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Update(this.encomendas, eid, WasteMeNotSpec.Encomenda.create(eid, anuncioId, compradorId, (_0_a).dtor_produtorId, WasteMeNotSpec.Option<Dafny.ISequence<Dafny.Rune>>.create_None(), qtdKg, precoAcordado, WasteMeNotSpec.EstadoEncomenda.create_Pendente()));
      return eid;
    }
    public WasteMeNotSpec._IErroAnuncio VerificarProdutorAutenticado(Dafny.ISequence<Dafny.Rune> uid) {
      if (!(this.utilizadores).Contains(uid)) {
        return WasteMeNotSpec.ErroAnuncio.create_SessaoNaoIniciada();
      } else if (!object.Equals((Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(this.utilizadores,uid)).dtor_estadoConta, WasteMeNotSpec.EstadoConta.create_Ativa())) {
        return WasteMeNotSpec.ErroAnuncio.create_ContaSuspensa();
      } else if (!(this.sessoesAtivas).Contains(uid)) {
        return WasteMeNotSpec.ErroAnuncio.create_SessaoNaoIniciada();
      } else if (!object.Equals((Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(this.utilizadores,uid)).dtor_papel, WasteMeNotSpec.Papel.create_Produtor())) {
        return WasteMeNotSpec.ErroAnuncio.create_UtilizadorNaoProdutor();
      } else {
        return WasteMeNotSpec.ErroAnuncio.create_SemErro();
      }
    }
    public void AplicarSugestaoFoto(Dafny.ISequence<Dafny.Rune> produtorId, WasteMeNotSpec._ISugestaoFoto sugestao, out bool ok, out WasteMeNotSpec._IErroAnuncio erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroAnuncio.Default();
      if (!((this).ProdutorAutenticado(produtorId))) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroAnuncio _rhs1 = (this).VerificarProdutorAutenticado(produtorId);
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      WasteMeNotSpec._ISugestaoFoto _source0 = sugestao;
      {
        if (_source0.is_SemSugestao) {
          bool _rhs2 = false;
          WasteMeNotSpec._IErroAnuncio _rhs3 = WasteMeNotSpec.ErroAnuncio.create_FotografiaSemUtilidade();
          ok = _rhs2;
          erro = _rhs3;
          return ;
          goto after_match0;
        }
      }
      {
        Dafny.ISequence<Dafny.Rune> _0_prod = _source0.dtor_produto;
        BigInteger _1_qtd = _source0.dtor_quantidadeKg;
        if ((!(WasteMeNotSpec.__default.ProdutoValido(_0_prod))) || (!(WasteMeNotSpec.__default.QuantidadeValida(_1_qtd)))) {
          bool _rhs4 = false;
          WasteMeNotSpec._IErroAnuncio _rhs5 = WasteMeNotSpec.ErroAnuncio.create_FotografiaSemUtilidade();
          ok = _rhs4;
          erro = _rhs5;
          return ;
        }
        WasteMeNotSpec._IRascunhoAnuncio _2_base;
        if ((this.rascunhos).Contains(produtorId)) {
          _2_base = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Select(this.rascunhos,produtorId);
        } else {
          _2_base = WasteMeNotSpec.__default.RascunhoVazio(produtorId);
        }
        WasteMeNotSpec._IRascunhoAnuncio _3_atualizado;
        WasteMeNotSpec._IRascunhoAnuncio _4_dt__update__tmp_h1 = _2_base;
        WasteMeNotSpec._IOption<BigInteger> _5_dt__update_hquantidadeKg_h1 = WasteMeNotSpec.Option<BigInteger>.create_Some(_1_qtd);
        WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> _6_dt__update_hproduto_h1 = WasteMeNotSpec.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(_0_prod);
        bool _7_dt__update_htemFoto_h1 = true;
        _3_atualizado = WasteMeNotSpec.RascunhoAnuncio.create((_4_dt__update__tmp_h1).dtor_produtorId, _7_dt__update_htemFoto_h1, _6_dt__update_hproduto_h1, _5_dt__update_hquantidadeKg_h1, (_4_dt__update__tmp_h1).dtor_precoCentimos, (_4_dt__update__tmp_h1).dtor_modoRecolha, (_4_dt__update__tmp_h1).dtor_permiteEntrega, (_4_dt__update__tmp_h1).dtor_taxaEntregaCentimos, (_4_dt__update__tmp_h1).dtor_disponivelAte);
        (this).rascunhos = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Update(this.rascunhos, produtorId, _3_atualizado);
        bool _rhs6 = true;
        WasteMeNotSpec._IErroAnuncio _rhs7 = WasteMeNotSpec.ErroAnuncio.create_SemErro();
        ok = _rhs6;
        erro = _rhs7;
        return ;
      }
    after_match0: ;
    }
    public void ConfirmarOuCorrigirProdutoEQuantidade(Dafny.ISequence<Dafny.Rune> produtorId, Dafny.ISequence<Dafny.Rune> produto, BigInteger quantidadeKg, out bool ok, out WasteMeNotSpec._IErroAnuncio erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroAnuncio.Default();
      if (!((this).ProdutorAutenticado(produtorId))) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroAnuncio _rhs1 = (this).VerificarProdutorAutenticado(produtorId);
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      if (!(WasteMeNotSpec.__default.ProdutoValido(produto))) {
        bool _rhs2 = false;
        WasteMeNotSpec._IErroAnuncio _rhs3 = WasteMeNotSpec.ErroAnuncio.create_ProdutoInvalido();
        ok = _rhs2;
        erro = _rhs3;
        return ;
      }
      if (!(WasteMeNotSpec.__default.QuantidadeValida(quantidadeKg))) {
        bool _rhs4 = false;
        WasteMeNotSpec._IErroAnuncio _rhs5 = WasteMeNotSpec.ErroAnuncio.create_QuantidadeInvalida();
        ok = _rhs4;
        erro = _rhs5;
        return ;
      }
      WasteMeNotSpec._IRascunhoAnuncio _0_base;
      if ((this.rascunhos).Contains(produtorId)) {
        _0_base = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Select(this.rascunhos,produtorId);
      } else {
        _0_base = WasteMeNotSpec.__default.RascunhoVazio(produtorId);
      }
      WasteMeNotSpec._IRascunhoAnuncio _1_atualizado;
      WasteMeNotSpec._IRascunhoAnuncio _2_dt__update__tmp_h1 = _0_base;
      WasteMeNotSpec._IOption<BigInteger> _3_dt__update_hquantidadeKg_h1 = WasteMeNotSpec.Option<BigInteger>.create_Some(quantidadeKg);
      WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>> _4_dt__update_hproduto_h1 = WasteMeNotSpec.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(produto);
      _1_atualizado = WasteMeNotSpec.RascunhoAnuncio.create((_2_dt__update__tmp_h1).dtor_produtorId, (_2_dt__update__tmp_h1).dtor_temFoto, _4_dt__update_hproduto_h1, _3_dt__update_hquantidadeKg_h1, (_2_dt__update__tmp_h1).dtor_precoCentimos, (_2_dt__update__tmp_h1).dtor_modoRecolha, (_2_dt__update__tmp_h1).dtor_permiteEntrega, (_2_dt__update__tmp_h1).dtor_taxaEntregaCentimos, (_2_dt__update__tmp_h1).dtor_disponivelAte);
      (this).rascunhos = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Update(this.rascunhos, produtorId, _1_atualizado);
      bool _rhs6 = true;
      WasteMeNotSpec._IErroAnuncio _rhs7 = WasteMeNotSpec.ErroAnuncio.create_SemErro();
      ok = _rhs6;
      erro = _rhs7;
      return ;
    }
    public void DefinirPreco(Dafny.ISequence<Dafny.Rune> produtorId, BigInteger precoCentimos, out bool ok, out WasteMeNotSpec._IErroAnuncio erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroAnuncio.Default();
      if (!((this).ProdutorAutenticado(produtorId))) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroAnuncio _rhs1 = (this).VerificarProdutorAutenticado(produtorId);
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      if (!(WasteMeNotSpec.__default.PrecoValido(precoCentimos))) {
        bool _rhs2 = false;
        WasteMeNotSpec._IErroAnuncio _rhs3 = WasteMeNotSpec.ErroAnuncio.create_PrecoInvalido();
        ok = _rhs2;
        erro = _rhs3;
        return ;
      }
      WasteMeNotSpec._IRascunhoAnuncio _0_base;
      if ((this.rascunhos).Contains(produtorId)) {
        _0_base = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Select(this.rascunhos,produtorId);
      } else {
        _0_base = WasteMeNotSpec.__default.RascunhoVazio(produtorId);
      }
      WasteMeNotSpec._IRascunhoAnuncio _1_atualizado;
      WasteMeNotSpec._IRascunhoAnuncio _2_dt__update__tmp_h1 = _0_base;
      WasteMeNotSpec._IOption<BigInteger> _3_dt__update_hprecoCentimos_h1 = WasteMeNotSpec.Option<BigInteger>.create_Some(precoCentimos);
      _1_atualizado = WasteMeNotSpec.RascunhoAnuncio.create((_2_dt__update__tmp_h1).dtor_produtorId, (_2_dt__update__tmp_h1).dtor_temFoto, (_2_dt__update__tmp_h1).dtor_produto, (_2_dt__update__tmp_h1).dtor_quantidadeKg, _3_dt__update_hprecoCentimos_h1, (_2_dt__update__tmp_h1).dtor_modoRecolha, (_2_dt__update__tmp_h1).dtor_permiteEntrega, (_2_dt__update__tmp_h1).dtor_taxaEntregaCentimos, (_2_dt__update__tmp_h1).dtor_disponivelAte);
      (this).rascunhos = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Update(this.rascunhos, produtorId, _1_atualizado);
      bool _rhs4 = true;
      WasteMeNotSpec._IErroAnuncio _rhs5 = WasteMeNotSpec.ErroAnuncio.create_SemErro();
      ok = _rhs4;
      erro = _rhs5;
      return ;
    }
    public void DefinirRecolhaEValidade(Dafny.ISequence<Dafny.Rune> produtorId, WasteMeNotSpec._IModoRecolha modo, bool permiteEntrega, BigInteger taxaEntregaCentimos, BigInteger disponivelAte, out bool ok, out WasteMeNotSpec._IErroAnuncio erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroAnuncio.Default();
      if (!((this).ProdutorAutenticado(produtorId))) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroAnuncio _rhs1 = (this).VerificarProdutorAutenticado(produtorId);
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      WasteMeNotSpec._IUtilizador _0_u;
      _0_u = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(this.utilizadores,produtorId);
      if (!(WasteMeNotSpec.__default.ModoRecolhaValido(modo, (_0_u).dtor_localQuinta))) {
        bool _rhs2 = false;
        WasteMeNotSpec._IErroAnuncio _rhs3 = WasteMeNotSpec.ErroAnuncio.create_LocalRecolhaInvalido();
        ok = _rhs2;
        erro = _rhs3;
        return ;
      }
      if (!(WasteMeNotSpec.__default.TaxaEntregaValida(permiteEntrega, taxaEntregaCentimos))) {
        bool _rhs4 = false;
        WasteMeNotSpec._IErroAnuncio _rhs5 = WasteMeNotSpec.ErroAnuncio.create_TaxaEntregaInvalida();
        ok = _rhs4;
        erro = _rhs5;
        return ;
      }
      if (!(WasteMeNotSpec.__default.DataLimiteValida(disponivelAte, this.relogioAtual))) {
        bool _rhs6 = false;
        WasteMeNotSpec._IErroAnuncio _rhs7 = WasteMeNotSpec.ErroAnuncio.create_DataLimiteInvalida();
        ok = _rhs6;
        erro = _rhs7;
        return ;
      }
      WasteMeNotSpec._IRascunhoAnuncio _1_base;
      if ((this.rascunhos).Contains(produtorId)) {
        _1_base = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Select(this.rascunhos,produtorId);
      } else {
        _1_base = WasteMeNotSpec.__default.RascunhoVazio(produtorId);
      }
      WasteMeNotSpec._IRascunhoAnuncio _2_atualizado;
      WasteMeNotSpec._IRascunhoAnuncio _3_dt__update__tmp_h1 = _1_base;
      WasteMeNotSpec._IOption<BigInteger> _4_dt__update_hdisponivelAte_h1 = WasteMeNotSpec.Option<BigInteger>.create_Some(disponivelAte);
      BigInteger _5_dt__update_htaxaEntregaCentimos_h1 = taxaEntregaCentimos;
      bool _6_dt__update_hpermiteEntrega_h1 = permiteEntrega;
      WasteMeNotSpec._IOption<WasteMeNotSpec._IModoRecolha> _7_dt__update_hmodoRecolha_h1 = WasteMeNotSpec.Option<WasteMeNotSpec._IModoRecolha>.create_Some(modo);
      _2_atualizado = WasteMeNotSpec.RascunhoAnuncio.create((_3_dt__update__tmp_h1).dtor_produtorId, (_3_dt__update__tmp_h1).dtor_temFoto, (_3_dt__update__tmp_h1).dtor_produto, (_3_dt__update__tmp_h1).dtor_quantidadeKg, (_3_dt__update__tmp_h1).dtor_precoCentimos, _7_dt__update_hmodoRecolha_h1, _6_dt__update_hpermiteEntrega_h1, _5_dt__update_htaxaEntregaCentimos_h1, _4_dt__update_hdisponivelAte_h1);
      (this).rascunhos = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Update(this.rascunhos, produtorId, _2_atualizado);
      bool _rhs8 = true;
      WasteMeNotSpec._IErroAnuncio _rhs9 = WasteMeNotSpec.ErroAnuncio.create_SemErro();
      ok = _rhs8;
      erro = _rhs9;
      return ;
    }
    public void PublicarAnuncio(Dafny.ISequence<Dafny.Rune> produtorId, bool temRede, out bool ok, out WasteMeNotSpec._IErroAnuncio erro, out WasteMeNotSpec._IOption<BigInteger> anuncioId)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroAnuncio.Default();
      anuncioId = WasteMeNotSpec.Option<BigInteger>.Default();
      if (!((this).ProdutorAutenticado(produtorId))) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroAnuncio _rhs1 = (this).VerificarProdutorAutenticado(produtorId);
        WasteMeNotSpec._IOption<BigInteger> _rhs2 = WasteMeNotSpec.Option<BigInteger>.create_None();
        ok = _rhs0;
        erro = _rhs1;
        anuncioId = _rhs2;
        return ;
      }
      if (!(this.rascunhos).Contains(produtorId)) {
        bool _rhs3 = false;
        WasteMeNotSpec._IErroAnuncio _rhs4 = WasteMeNotSpec.ErroAnuncio.create_RascunhoIncompleto();
        WasteMeNotSpec._IOption<BigInteger> _rhs5 = WasteMeNotSpec.Option<BigInteger>.create_None();
        ok = _rhs3;
        erro = _rhs4;
        anuncioId = _rhs5;
        return ;
      }
      WasteMeNotSpec._IRascunhoAnuncio _0_r;
      _0_r = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Select(this.rascunhos,produtorId);
      WasteMeNotSpec._IUtilizador _1_u;
      _1_u = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(this.utilizadores,produtorId);
      if (((((((_0_r).dtor_produto).is_None) || (((_0_r).dtor_quantidadeKg).is_None)) || (((_0_r).dtor_precoCentimos).is_None)) || (((_0_r).dtor_modoRecolha).is_None)) || (((_0_r).dtor_disponivelAte).is_None)) {
        bool _rhs6 = false;
        WasteMeNotSpec._IErroAnuncio _rhs7 = WasteMeNotSpec.ErroAnuncio.create_RascunhoIncompleto();
        WasteMeNotSpec._IOption<BigInteger> _rhs8 = WasteMeNotSpec.Option<BigInteger>.create_None();
        ok = _rhs6;
        erro = _rhs7;
        anuncioId = _rhs8;
        return ;
      }
      if (!(WasteMeNotSpec.__default.DataLimiteValida(((_0_r).dtor_disponivelAte).dtor_value, this.relogioAtual))) {
        bool _rhs9 = false;
        WasteMeNotSpec._IErroAnuncio _rhs10 = WasteMeNotSpec.ErroAnuncio.create_DataLimiteInvalida();
        WasteMeNotSpec._IOption<BigInteger> _rhs11 = WasteMeNotSpec.Option<BigInteger>.create_None();
        ok = _rhs9;
        erro = _rhs10;
        anuncioId = _rhs11;
        return ;
      }
      if (!(WasteMeNotSpec.__default.RascunhoCompletoEValido(_0_r, _1_u, this.relogioAtual))) {
        bool _rhs12 = false;
        WasteMeNotSpec._IErroAnuncio _rhs13 = WasteMeNotSpec.ErroAnuncio.create_RascunhoIncompleto();
        WasteMeNotSpec._IOption<BigInteger> _rhs14 = WasteMeNotSpec.Option<BigInteger>.create_None();
        ok = _rhs12;
        erro = _rhs13;
        anuncioId = _rhs14;
        return ;
      }
      BigInteger _2_id;
      _2_id = this.proximoAnuncioId;
      (this).proximoAnuncioId = (this.proximoAnuncioId) + (BigInteger.One);
      WasteMeNotSpec._IEstadoAnuncio _3_estadoInicial;
      if (temRede) {
        _3_estadoInicial = WasteMeNotSpec.EstadoAnuncio.create_Ativo();
      } else {
        _3_estadoInicial = WasteMeNotSpec.EstadoAnuncio.create_PorEnviar();
      }
      Dafny.ISequence<Dafny.Rune> _4_localPublico;
      _4_localPublico = WasteMeNotSpec.__default.ResolverLocalRecolha(((_0_r).dtor_modoRecolha).dtor_value, (_1_u).dtor_localQuinta);
      WasteMeNotSpec._IAnuncio _5_novoAnuncio;
      _5_novoAnuncio = WasteMeNotSpec.Anuncio.create(_2_id, produtorId, (_0_r).dtor_temFoto, ((_0_r).dtor_produto).dtor_value, ((_0_r).dtor_quantidadeKg).dtor_value, ((_0_r).dtor_quantidadeKg).dtor_value, ((_0_r).dtor_precoCentimos).dtor_value, _4_localPublico, ((_0_r).dtor_modoRecolha).dtor_value, (_0_r).dtor_permiteEntrega, (_0_r).dtor_taxaEntregaCentimos, ((_0_r).dtor_disponivelAte).dtor_value, _3_estadoInicial);
      (this).anuncios = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Update(this.anuncios, _2_id, _5_novoAnuncio);
      (this).ordemAnuncios = Dafny.Sequence<BigInteger>.Concat(this.ordemAnuncios, Dafny.Sequence<BigInteger>.FromElements(_2_id));
      (this).rascunhos = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IRascunhoAnuncio>.Subtract(this.rascunhos, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(produtorId));
      bool _rhs15 = true;
      WasteMeNotSpec._IErroAnuncio _rhs16 = WasteMeNotSpec.ErroAnuncio.create_SemErro();
      WasteMeNotSpec._IOption<BigInteger> _rhs17 = WasteMeNotSpec.Option<BigInteger>.create_Some(_2_id);
      ok = _rhs15;
      erro = _rhs16;
      anuncioId = _rhs17;
      return ;
    }
    public void SincronizarAnuncioOffline(Dafny.ISequence<Dafny.Rune> produtorId, BigInteger anuncioId, out bool ok, out WasteMeNotSpec._IErroAnuncio erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroAnuncio.Default();
      if (!((this).ProdutorAutenticado(produtorId))) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroAnuncio _rhs1 = (this).VerificarProdutorAutenticado(produtorId);
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      if (!(this.anuncios).Contains(anuncioId)) {
        bool _rhs2 = false;
        WasteMeNotSpec._IErroAnuncio _rhs3 = WasteMeNotSpec.ErroAnuncio.create_AnuncioInexistente();
        ok = _rhs2;
        erro = _rhs3;
        return ;
      }
      WasteMeNotSpec._IAnuncio _0_a;
      _0_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,anuncioId);
      if (!((_0_a).dtor_produtorId).Equals(produtorId)) {
        bool _rhs4 = false;
        WasteMeNotSpec._IErroAnuncio _rhs5 = WasteMeNotSpec.ErroAnuncio.create_NaoEProprietario();
        ok = _rhs4;
        erro = _rhs5;
        return ;
      }
      if (!object.Equals((_0_a).dtor_estado, WasteMeNotSpec.EstadoAnuncio.create_PorEnviar())) {
        bool _rhs6 = false;
        WasteMeNotSpec._IErroAnuncio _rhs7 = WasteMeNotSpec.ErroAnuncio.create_EstadoAnuncioInvalido();
        ok = _rhs6;
        erro = _rhs7;
        return ;
      }
      if (!(WasteMeNotSpec.__default.DataLimiteValida((_0_a).dtor_disponivelAte, this.relogioAtual))) {
        bool _rhs8 = false;
        WasteMeNotSpec._IErroAnuncio _rhs9 = WasteMeNotSpec.ErroAnuncio.create_RascunhoExpirado();
        ok = _rhs8;
        erro = _rhs9;
        return ;
      }
      (this).anuncios = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Update(this.anuncios, anuncioId, Dafny.Helpers.Let<WasteMeNotSpec._IAnuncio, WasteMeNotSpec._IAnuncio>(_0_a, _pat_let0_0 => Dafny.Helpers.Let<WasteMeNotSpec._IAnuncio, WasteMeNotSpec._IAnuncio>(_pat_let0_0, _1_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoAnuncio, WasteMeNotSpec._IAnuncio>(WasteMeNotSpec.EstadoAnuncio.create_Ativo(), _pat_let1_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoAnuncio, WasteMeNotSpec._IAnuncio>(_pat_let1_0, _2_dt__update_hestado_h1 => WasteMeNotSpec.Anuncio.create((_1_dt__update__tmp_h1).dtor_id, (_1_dt__update__tmp_h1).dtor_produtorId, (_1_dt__update__tmp_h1).dtor_temFoto, (_1_dt__update__tmp_h1).dtor_produto, (_1_dt__update__tmp_h1).dtor_quantidadeInicialKg, (_1_dt__update__tmp_h1).dtor_qtdDisponivelKg, (_1_dt__update__tmp_h1).dtor_precoCentimos, (_1_dt__update__tmp_h1).dtor_localRecolhaPublico, (_1_dt__update__tmp_h1).dtor_modoRecolha, (_1_dt__update__tmp_h1).dtor_permiteEntrega, (_1_dt__update__tmp_h1).dtor_taxaEntregaCentimos, (_1_dt__update__tmp_h1).dtor_disponivelAte, _2_dt__update_hestado_h1))))));
      bool _rhs10 = true;
      WasteMeNotSpec._IErroAnuncio _rhs11 = WasteMeNotSpec.ErroAnuncio.create_SemErro();
      ok = _rhs10;
      erro = _rhs11;
      return ;
    }
    public void DescartarAnuncioOffline(Dafny.ISequence<Dafny.Rune> produtorId, BigInteger anuncioId, out bool ok, out WasteMeNotSpec._IErroAnuncio erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroAnuncio.Default();
      if (!((this).ProdutorAutenticado(produtorId))) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroAnuncio _rhs1 = (this).VerificarProdutorAutenticado(produtorId);
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      if (!(this.anuncios).Contains(anuncioId)) {
        bool _rhs2 = false;
        WasteMeNotSpec._IErroAnuncio _rhs3 = WasteMeNotSpec.ErroAnuncio.create_AnuncioInexistente();
        ok = _rhs2;
        erro = _rhs3;
        return ;
      }
      WasteMeNotSpec._IAnuncio _0_a;
      _0_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,anuncioId);
      if (!((_0_a).dtor_produtorId).Equals(produtorId)) {
        bool _rhs4 = false;
        WasteMeNotSpec._IErroAnuncio _rhs5 = WasteMeNotSpec.ErroAnuncio.create_NaoEProprietario();
        ok = _rhs4;
        erro = _rhs5;
        return ;
      }
      if (!object.Equals((_0_a).dtor_estado, WasteMeNotSpec.EstadoAnuncio.create_PorEnviar())) {
        bool _rhs6 = false;
        WasteMeNotSpec._IErroAnuncio _rhs7 = WasteMeNotSpec.ErroAnuncio.create_EstadoAnuncioInvalido();
        ok = _rhs6;
        erro = _rhs7;
        return ;
      }
      (this).anuncios = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Update(this.anuncios, anuncioId, Dafny.Helpers.Let<WasteMeNotSpec._IAnuncio, WasteMeNotSpec._IAnuncio>(_0_a, _pat_let2_0 => Dafny.Helpers.Let<WasteMeNotSpec._IAnuncio, WasteMeNotSpec._IAnuncio>(_pat_let2_0, _1_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoAnuncio, WasteMeNotSpec._IAnuncio>(WasteMeNotSpec.EstadoAnuncio.create_Retirado(), _pat_let3_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoAnuncio, WasteMeNotSpec._IAnuncio>(_pat_let3_0, _2_dt__update_hestado_h1 => WasteMeNotSpec.Anuncio.create((_1_dt__update__tmp_h1).dtor_id, (_1_dt__update__tmp_h1).dtor_produtorId, (_1_dt__update__tmp_h1).dtor_temFoto, (_1_dt__update__tmp_h1).dtor_produto, (_1_dt__update__tmp_h1).dtor_quantidadeInicialKg, (_1_dt__update__tmp_h1).dtor_qtdDisponivelKg, (_1_dt__update__tmp_h1).dtor_precoCentimos, (_1_dt__update__tmp_h1).dtor_localRecolhaPublico, (_1_dt__update__tmp_h1).dtor_modoRecolha, (_1_dt__update__tmp_h1).dtor_permiteEntrega, (_1_dt__update__tmp_h1).dtor_taxaEntregaCentimos, (_1_dt__update__tmp_h1).dtor_disponivelAte, _2_dt__update_hestado_h1))))));
      bool _rhs8 = true;
      WasteMeNotSpec._IErroAnuncio _rhs9 = WasteMeNotSpec.ErroAnuncio.create_SemErro();
      ok = _rhs8;
      erro = _rhs9;
      return ;
    }
    public void RetirarAnuncio(Dafny.ISequence<Dafny.Rune> produtorId, BigInteger anuncioId, out bool ok, out WasteMeNotSpec._IErroAnuncio erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroAnuncio.Default();
      if (!((this).ProdutorAutenticado(produtorId))) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroAnuncio _rhs1 = (this).VerificarProdutorAutenticado(produtorId);
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      if (!(this.anuncios).Contains(anuncioId)) {
        bool _rhs2 = false;
        WasteMeNotSpec._IErroAnuncio _rhs3 = WasteMeNotSpec.ErroAnuncio.create_AnuncioInexistente();
        ok = _rhs2;
        erro = _rhs3;
        return ;
      }
      WasteMeNotSpec._IAnuncio _0_a;
      _0_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,anuncioId);
      if (!((_0_a).dtor_produtorId).Equals(produtorId)) {
        bool _rhs4 = false;
        WasteMeNotSpec._IErroAnuncio _rhs5 = WasteMeNotSpec.ErroAnuncio.create_NaoEProprietario();
        ok = _rhs4;
        erro = _rhs5;
        return ;
      }
      if (!object.Equals((_0_a).dtor_estado, WasteMeNotSpec.EstadoAnuncio.create_Ativo())) {
        bool _rhs6 = false;
        WasteMeNotSpec._IErroAnuncio _rhs7 = WasteMeNotSpec.ErroAnuncio.create_EstadoAnuncioInvalido();
        ok = _rhs6;
        erro = _rhs7;
        return ;
      }
      if ((this).TemEncomendasAtivas(anuncioId)) {
        bool _rhs8 = false;
        WasteMeNotSpec._IErroAnuncio _rhs9 = WasteMeNotSpec.ErroAnuncio.create_EncomendasAtivasExistentes();
        ok = _rhs8;
        erro = _rhs9;
        return ;
      }
      (this).anuncios = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Update(this.anuncios, anuncioId, Dafny.Helpers.Let<WasteMeNotSpec._IAnuncio, WasteMeNotSpec._IAnuncio>(_0_a, _pat_let4_0 => Dafny.Helpers.Let<WasteMeNotSpec._IAnuncio, WasteMeNotSpec._IAnuncio>(_pat_let4_0, _1_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoAnuncio, WasteMeNotSpec._IAnuncio>(WasteMeNotSpec.EstadoAnuncio.create_Retirado(), _pat_let5_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoAnuncio, WasteMeNotSpec._IAnuncio>(_pat_let5_0, _2_dt__update_hestado_h1 => WasteMeNotSpec.Anuncio.create((_1_dt__update__tmp_h1).dtor_id, (_1_dt__update__tmp_h1).dtor_produtorId, (_1_dt__update__tmp_h1).dtor_temFoto, (_1_dt__update__tmp_h1).dtor_produto, (_1_dt__update__tmp_h1).dtor_quantidadeInicialKg, (_1_dt__update__tmp_h1).dtor_qtdDisponivelKg, (_1_dt__update__tmp_h1).dtor_precoCentimos, (_1_dt__update__tmp_h1).dtor_localRecolhaPublico, (_1_dt__update__tmp_h1).dtor_modoRecolha, (_1_dt__update__tmp_h1).dtor_permiteEntrega, (_1_dt__update__tmp_h1).dtor_taxaEntregaCentimos, (_1_dt__update__tmp_h1).dtor_disponivelAte, _2_dt__update_hestado_h1))))));
      bool _rhs10 = true;
      WasteMeNotSpec._IErroAnuncio _rhs11 = WasteMeNotSpec.ErroAnuncio.create_SemErro();
      ok = _rhs10;
      erro = _rhs11;
      return ;
    }
    public void AvancarRelogioEExpirar(BigInteger horas)
    {
      (this).relogioAtual = (this.relogioAtual) + (horas);
      BigInteger _0_i;
      _0_i = BigInteger.Zero;
      while ((_0_i) < (new BigInteger((this.ordemAnuncios).Count))) {
        BigInteger _1_aid;
        _1_aid = (this.ordemAnuncios).Select(_0_i);
        WasteMeNotSpec._IAnuncio _2_a;
        _2_a = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,_1_aid);
        if ((object.Equals((_2_a).dtor_estado, WasteMeNotSpec.EstadoAnuncio.create_Ativo())) && (((_2_a).dtor_disponivelAte) <= (this.relogioAtual))) {
          (this).anuncios = Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Update(this.anuncios, _1_aid, Dafny.Helpers.Let<WasteMeNotSpec._IAnuncio, WasteMeNotSpec._IAnuncio>(_2_a, _pat_let6_0 => Dafny.Helpers.Let<WasteMeNotSpec._IAnuncio, WasteMeNotSpec._IAnuncio>(_pat_let6_0, _3_dt__update__tmp_h2 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoAnuncio, WasteMeNotSpec._IAnuncio>(WasteMeNotSpec.EstadoAnuncio.create_Expirado(), _pat_let7_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoAnuncio, WasteMeNotSpec._IAnuncio>(_pat_let7_0, _4_dt__update_hestado_h2 => WasteMeNotSpec.Anuncio.create((_3_dt__update__tmp_h2).dtor_id, (_3_dt__update__tmp_h2).dtor_produtorId, (_3_dt__update__tmp_h2).dtor_temFoto, (_3_dt__update__tmp_h2).dtor_produto, (_3_dt__update__tmp_h2).dtor_quantidadeInicialKg, (_3_dt__update__tmp_h2).dtor_qtdDisponivelKg, (_3_dt__update__tmp_h2).dtor_precoCentimos, (_3_dt__update__tmp_h2).dtor_localRecolhaPublico, (_3_dt__update__tmp_h2).dtor_modoRecolha, (_3_dt__update__tmp_h2).dtor_permiteEntrega, (_3_dt__update__tmp_h2).dtor_taxaEntregaCentimos, (_3_dt__update__tmp_h2).dtor_disponivelAte, _4_dt__update_hestado_h2))))));
        }
        _0_i = (_0_i) + (BigInteger.One);
      }
    }
    public Dafny.ISequence<BigInteger> ListarAnunciosVisiveis()
    {
      Dafny.ISequence<BigInteger> visiveis = Dafny.Sequence<BigInteger>.Empty;
      visiveis = Dafny.Sequence<BigInteger>.FromElements();
      BigInteger _0_i;
      _0_i = BigInteger.Zero;
      while ((_0_i) < (new BigInteger((this.ordemAnuncios).Count))) {
        BigInteger _1_aid;
        _1_aid = (this.ordemAnuncios).Select(_0_i);
        if (WasteMeNotSpec.__default.AnuncioVisivelACompradores(Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,_1_aid), this.relogioAtual)) {
          visiveis = Dafny.Sequence<BigInteger>.Concat(visiveis, Dafny.Sequence<BigInteger>.FromElements(_1_aid));
        }
        _0_i = (_0_i) + (BigInteger.One);
      }
      return visiveis;
    }
    public bool JaAvaliou(BigInteger eid, Dafny.ISequence<Dafny.Rune> avaliadorId, Dafny.ISequence<Dafny.Rune> avaliadoId)
    {
      return Dafny.Helpers.Id<Func<BigInteger, Dafny.ISequence<Dafny.Rune>, Dafny.ISequence<Dafny.Rune>, bool>>((_0_eid, _1_avaliadorId, _2_avaliadoId) => Dafny.Helpers.Quantifier<BigInteger>((this.avaliacoes).Keys.Elements, false, (((_exists_var_0) => {
        BigInteger _3_avid = (BigInteger)_exists_var_0;
        return ((((this.avaliacoes).Contains(_3_avid)) && (((Dafny.Map<BigInteger, WasteMeNotSpec._IAvaliacao>.Select(this.avaliacoes,_3_avid)).dtor_encomendaId) == (_0_eid))) && (((Dafny.Map<BigInteger, WasteMeNotSpec._IAvaliacao>.Select(this.avaliacoes,_3_avid)).dtor_avaliadorId).Equals(_1_avaliadorId))) && (((Dafny.Map<BigInteger, WasteMeNotSpec._IAvaliacao>.Select(this.avaliacoes,_3_avid)).dtor_avaliadoId).Equals(_2_avaliadoId));
      }))))(eid, avaliadorId, avaliadoId);
    }
    public WasteMeNotSpec._IErroAvaliacao DiagnosticoAvaliacao(Dafny.ISequence<Dafny.Rune> avaliadorId, Dafny.ISequence<Dafny.Rune> avaliadoId, BigInteger eid, BigInteger nota)
    {
      if (!(this.sessoesAtivas).Contains(avaliadorId)) {
        return WasteMeNotSpec.ErroAvaliacao.create_AvSessaoNaoIniciada();
      } else if (!(this.encomendas).Contains(eid)) {
        return WasteMeNotSpec.ErroAvaliacao.create_AvEncomendaInexistente();
      } else if (!object.Equals((Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Select(this.encomendas,eid)).dtor_estado, WasteMeNotSpec.EstadoEncomenda.create_Entregue())) {
        return WasteMeNotSpec.ErroAvaliacao.create_AvEncomendaNaoEntregue();
      } else if ((!(WasteMeNotSpec.__default.ParticipouNaEncomenda(avaliadorId, Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Select(this.encomendas,eid)))) || (!(WasteMeNotSpec.__default.ParticipouNaEncomenda(avaliadoId, Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Select(this.encomendas,eid))))) {
        return WasteMeNotSpec.ErroAvaliacao.create_AvNaoParticipante();
      } else if ((avaliadorId).Equals(avaliadoId)) {
        return WasteMeNotSpec.ErroAvaliacao.create_AvAutoAvaliacao();
      } else if (!(WasteMeNotSpec.__default.NotaEstrelasValida(nota))) {
        return WasteMeNotSpec.ErroAvaliacao.create_AvNotaInvalida();
      } else if ((this).JaAvaliou(eid, avaliadorId, avaliadoId)) {
        return WasteMeNotSpec.ErroAvaliacao.create_AvDuplicada();
      } else {
        return WasteMeNotSpec.ErroAvaliacao.create_AvOk();
      }
    }
    public void AtribuirTransportador(BigInteger eid, Dafny.ISequence<Dafny.Rune> tid)
    {
      var _pat_let_tv0 = tid;
      (this).encomendas = Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Update(this.encomendas, eid, Dafny.Helpers.Let<WasteMeNotSpec._IEncomenda, WasteMeNotSpec._IEncomenda>(Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Select(this.encomendas,eid), _pat_let8_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEncomenda, WasteMeNotSpec._IEncomenda>(_pat_let8_0, _0_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>>, WasteMeNotSpec._IEncomenda>(WasteMeNotSpec.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(_pat_let_tv0), _pat_let9_0 => Dafny.Helpers.Let<WasteMeNotSpec._IOption<Dafny.ISequence<Dafny.Rune>>, WasteMeNotSpec._IEncomenda>(_pat_let9_0, _1_dt__update_htransportadorId_h1 => WasteMeNotSpec.Encomenda.create((_0_dt__update__tmp_h1).dtor_id, (_0_dt__update__tmp_h1).dtor_anuncioId, (_0_dt__update__tmp_h1).dtor_compradorId, (_0_dt__update__tmp_h1).dtor_produtorId, _1_dt__update_htransportadorId_h1, (_0_dt__update__tmp_h1).dtor_qtdReservadaKg, (_0_dt__update__tmp_h1).dtor_precoAcordadoCentimos, (_0_dt__update__tmp_h1).dtor_estado))))));
    }
    public void MarcarEncomendaConfirmada(BigInteger eid)
    {
      (this).encomendas = Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Update(this.encomendas, eid, Dafny.Helpers.Let<WasteMeNotSpec._IEncomenda, WasteMeNotSpec._IEncomenda>(Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Select(this.encomendas,eid), _pat_let10_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEncomenda, WasteMeNotSpec._IEncomenda>(_pat_let10_0, _0_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoEncomenda, WasteMeNotSpec._IEncomenda>(WasteMeNotSpec.EstadoEncomenda.create_Confirmada(), _pat_let11_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoEncomenda, WasteMeNotSpec._IEncomenda>(_pat_let11_0, _1_dt__update_hestado_h1 => WasteMeNotSpec.Encomenda.create((_0_dt__update__tmp_h1).dtor_id, (_0_dt__update__tmp_h1).dtor_anuncioId, (_0_dt__update__tmp_h1).dtor_compradorId, (_0_dt__update__tmp_h1).dtor_produtorId, (_0_dt__update__tmp_h1).dtor_transportadorId, (_0_dt__update__tmp_h1).dtor_qtdReservadaKg, (_0_dt__update__tmp_h1).dtor_precoAcordadoCentimos, _1_dt__update_hestado_h1))))));
    }
    public void MarcarEncomendaEntregue(BigInteger eid)
    {
      (this).encomendas = Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Update(this.encomendas, eid, Dafny.Helpers.Let<WasteMeNotSpec._IEncomenda, WasteMeNotSpec._IEncomenda>(Dafny.Map<BigInteger, WasteMeNotSpec._IEncomenda>.Select(this.encomendas,eid), _pat_let12_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEncomenda, WasteMeNotSpec._IEncomenda>(_pat_let12_0, _0_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoEncomenda, WasteMeNotSpec._IEncomenda>(WasteMeNotSpec.EstadoEncomenda.create_Entregue(), _pat_let13_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoEncomenda, WasteMeNotSpec._IEncomenda>(_pat_let13_0, _1_dt__update_hestado_h1 => WasteMeNotSpec.Encomenda.create((_0_dt__update__tmp_h1).dtor_id, (_0_dt__update__tmp_h1).dtor_anuncioId, (_0_dt__update__tmp_h1).dtor_compradorId, (_0_dt__update__tmp_h1).dtor_produtorId, (_0_dt__update__tmp_h1).dtor_transportadorId, (_0_dt__update__tmp_h1).dtor_qtdReservadaKg, (_0_dt__update__tmp_h1).dtor_precoAcordadoCentimos, _1_dt__update_hestado_h1))))));
    }
    public void RegistarAvaliacao(Dafny.ISequence<Dafny.Rune> avaliadorId, Dafny.ISequence<Dafny.Rune> avaliadoId, BigInteger eid, BigInteger nota, Dafny.ISequence<Dafny.Rune> comentario, out bool ok, out WasteMeNotSpec._IErroAvaliacao erro, out WasteMeNotSpec._IOption<BigInteger> avaliacaoId)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroAvaliacao.Default();
      avaliacaoId = WasteMeNotSpec.Option<BigInteger>.Default();
      WasteMeNotSpec._IErroAvaliacao _0_diag;
      _0_diag = (this).DiagnosticoAvaliacao(avaliadorId, avaliadoId, eid, nota);
      if (!object.Equals(_0_diag, WasteMeNotSpec.ErroAvaliacao.create_AvOk())) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroAvaliacao _rhs1 = _0_diag;
        WasteMeNotSpec._IOption<BigInteger> _rhs2 = WasteMeNotSpec.Option<BigInteger>.create_None();
        ok = _rhs0;
        erro = _rhs1;
        avaliacaoId = _rhs2;
        return ;
      }
      BigInteger _1_avid;
      _1_avid = this.proximaAvaliacaoId;
      WasteMeNotSpec._IUtilizador _2_u;
      _2_u = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(this.utilizadores,avaliadoId);
      var _pat_let_tv0 = _2_u;
      var _pat_let_tv1 = _2_u;
      var _pat_let_tv2 = nota;
      (this).utilizadores = Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Update(this.utilizadores, avaliadoId, Dafny.Helpers.Let<WasteMeNotSpec._IUtilizador, WasteMeNotSpec._IUtilizador>(_2_u, _pat_let14_0 => Dafny.Helpers.Let<WasteMeNotSpec._IUtilizador, WasteMeNotSpec._IUtilizador>(_pat_let14_0, _3_dt__update__tmp_h1 => Dafny.Helpers.Let<BigInteger, WasteMeNotSpec._IUtilizador>(((_pat_let_tv0).dtor_totalAvaliacoes) + (BigInteger.One), _pat_let15_0 => Dafny.Helpers.Let<BigInteger, WasteMeNotSpec._IUtilizador>(_pat_let15_0, _4_dt__update_htotalAvaliacoes_h1 => Dafny.Helpers.Let<BigInteger, WasteMeNotSpec._IUtilizador>(((_pat_let_tv1).dtor_somaEstrelas) + (_pat_let_tv2), _pat_let16_0 => Dafny.Helpers.Let<BigInteger, WasteMeNotSpec._IUtilizador>(_pat_let16_0, _5_dt__update_hsomaEstrelas_h1 => WasteMeNotSpec.Utilizador.create((_3_dt__update__tmp_h1).dtor_id, (_3_dt__update__tmp_h1).dtor_nome, (_3_dt__update__tmp_h1).dtor_papel, (_3_dt__update__tmp_h1).dtor_estadoConta, (_3_dt__update__tmp_h1).dtor_localQuinta, _5_dt__update_hsomaEstrelas_h1, _4_dt__update_htotalAvaliacoes_h1))))))));
      (this).avaliacoes = Dafny.Map<BigInteger, WasteMeNotSpec._IAvaliacao>.Update(this.avaliacoes, _1_avid, WasteMeNotSpec.Avaliacao.create(_1_avid, eid, avaliadorId, avaliadoId, nota, comentario));
      (this).proximaAvaliacaoId = (this.proximaAvaliacaoId) + (BigInteger.One);
      bool _rhs3 = true;
      WasteMeNotSpec._IErroAvaliacao _rhs4 = WasteMeNotSpec.ErroAvaliacao.create_AvOk();
      WasteMeNotSpec._IOption<BigInteger> _rhs5 = WasteMeNotSpec.Option<BigInteger>.create_Some(_1_avid);
      ok = _rhs3;
      erro = _rhs4;
      avaliacaoId = _rhs5;
      return ;
    }
    public bool JaExisteNegociacaoAberta(BigInteger aid, Dafny.ISequence<Dafny.Rune> compradorId)
    {
      return Dafny.Helpers.Id<Func<BigInteger, Dafny.ISequence<Dafny.Rune>, bool>>((_0_aid, _1_compradorId) => Dafny.Helpers.Quantifier<BigInteger>((this.negociacoes).Keys.Elements, false, (((_exists_var_0) => {
        BigInteger _2_nid = (BigInteger)_exists_var_0;
        return ((((this.negociacoes).Contains(_2_nid)) && (((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,_2_nid)).dtor_anuncioId) == (_0_aid))) && (((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,_2_nid)).dtor_compradorId).Equals(_1_compradorId))) && (WasteMeNotSpec.__default.NegociacaoAberta(Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,_2_nid)));
      }))))(aid, compradorId);
    }
    public WasteMeNotSpec._IErroNegociacao DiagnosticoPropostaPreco(Dafny.ISequence<Dafny.Rune> compradorId, BigInteger aid, BigInteger preco)
    {
      if (!(this.sessoesAtivas).Contains(compradorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgSessaoNaoIniciada();
      } else if ((!(this.utilizadores).Contains(compradorId)) || (!object.Equals((Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(this.utilizadores,compradorId)).dtor_papel, WasteMeNotSpec.Papel.create_Comprador()))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgUtilizadorNaoComprador();
      } else if (!(this.anuncios).Contains(aid)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgAnuncioInexistente();
      } else if (!(WasteMeNotSpec.__default.AnuncioVisivelACompradores(Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,aid), this.relogioAtual))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgAnuncioIndisponivel();
      } else if (!(WasteMeNotSpec.__default.PrecoValido(preco))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgPrecoInvalido();
      } else if ((preco) == ((Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,aid)).dtor_precoCentimos)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgPrecoIgualAoAnuncio();
      } else if ((this).JaExisteNegociacaoAberta(aid, compradorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgJaExisteNegociacaoAberta();
      } else {
        return WasteMeNotSpec.ErroNegociacao.create_NgOk();
      }
    }
    public WasteMeNotSpec._IErroNegociacao DiagnosticoContraproposta(Dafny.ISequence<Dafny.Rune> uid, BigInteger nid, BigInteger preco)
    {
      if (!(this.sessoesAtivas).Contains(uid)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgSessaoNaoIniciada();
      } else if (!(this.negociacoes).Contains(nid)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoInexistente();
      } else if (!(WasteMeNotSpec.__default.NegociacaoAberta(Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoFechada();
      } else if ((!(uid).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_compradorId)) && (!(uid).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_produtorId))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNaoParticipante();
      } else if ((uid).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_ultimoProponenteId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNaoEOTurno();
      } else if (!(WasteMeNotSpec.__default.PrecoValido(preco))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgPrecoInvalido();
      } else if ((preco) == ((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_precoPropostoCentimos)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgPrecoIgualAoAtual();
      } else {
        return WasteMeNotSpec.ErroNegociacao.create_NgOk();
      }
    }
    public WasteMeNotSpec._IErroNegociacao DiagnosticoAceitarProposta(Dafny.ISequence<Dafny.Rune> uid, BigInteger nid)
    {
      if (!(this.sessoesAtivas).Contains(uid)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgSessaoNaoIniciada();
      } else if (!(this.negociacoes).Contains(nid)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoInexistente();
      } else if (!(WasteMeNotSpec.__default.NegociacaoAberta(Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoFechada();
      } else if ((!(uid).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_compradorId)) && (!(uid).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_produtorId))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNaoParticipante();
      } else if ((uid).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_ultimoProponenteId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNaoEOTurno();
      } else {
        return WasteMeNotSpec.ErroNegociacao.create_NgOk();
      }
    }
    public WasteMeNotSpec._IErroNegociacao DiagnosticoRejeitarProposta(Dafny.ISequence<Dafny.Rune> produtorId, BigInteger nid)
    {
      if (!(this.sessoesAtivas).Contains(produtorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgSessaoNaoIniciada();
      } else if (!(this.negociacoes).Contains(nid)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoInexistente();
      } else if (!(produtorId).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_produtorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgUtilizadorNaoProdutor();
      } else if (!(WasteMeNotSpec.__default.NegociacaoAberta(Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoFechada();
      } else if (!((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_ultimoProponenteId).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_compradorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNaoEOTurno();
      } else {
        return WasteMeNotSpec.ErroNegociacao.create_NgOk();
      }
    }
    public WasteMeNotSpec._IErroNegociacao DiagnosticoRetirarProposta(Dafny.ISequence<Dafny.Rune> compradorId, BigInteger nid)
    {
      if (!(this.sessoesAtivas).Contains(compradorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgSessaoNaoIniciada();
      } else if (!(this.negociacoes).Contains(nid)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoInexistente();
      } else if (!(compradorId).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_compradorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNaoParticipante();
      } else if (!(WasteMeNotSpec.__default.NegociacaoAberta(Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoFechada();
      } else if (!((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_ultimoProponenteId).Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_produtorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNaoEOTurno();
      } else {
        return WasteMeNotSpec.ErroNegociacao.create_NgOk();
      }
    }
    public WasteMeNotSpec._IErroNegociacao DiagnosticoEncomendaNegociada(Dafny.ISequence<Dafny.Rune> compradorId, BigInteger nid, BigInteger qtdKg)
    {
      if (!(this.sessoesAtivas).Contains(compradorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgSessaoNaoIniciada();
      } else if ((!(this.utilizadores).Contains(compradorId)) || (!object.Equals((Dafny.Map<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._IUtilizador>.Select(this.utilizadores,compradorId)).dtor_papel, WasteMeNotSpec.Papel.create_Comprador()))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgUtilizadorNaoComprador();
      } else if (!(this.negociacoes).Contains(nid)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoInexistente();
      } else if (!((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_compradorId).Equals(compradorId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNaoParticipante();
      } else if (!object.Equals((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_estado, WasteMeNotSpec.EstadoNegociacao.create_Aceite())) {
        return WasteMeNotSpec.ErroNegociacao.create_NgNegociacaoNaoAceite();
      } else if (!(this.anuncios).Contains((Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_anuncioId)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgAnuncioIndisponivel();
      } else if (!(WasteMeNotSpec.__default.AnuncioVisivelACompradores(Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,(Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_anuncioId), this.relogioAtual))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgAnuncioIndisponivel();
      } else if (!(WasteMeNotSpec.__default.QuantidadeValida(qtdKg))) {
        return WasteMeNotSpec.ErroNegociacao.create_NgQuantidadeInvalida();
      } else if ((qtdKg) > ((Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,(Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid)).dtor_anuncioId)).dtor_qtdDisponivelKg)) {
        return WasteMeNotSpec.ErroNegociacao.create_NgStockInsuficiente();
      } else {
        return WasteMeNotSpec.ErroNegociacao.create_NgOk();
      }
    }
    public void ProporPreco(Dafny.ISequence<Dafny.Rune> compradorId, BigInteger aid, BigInteger preco, out bool ok, out WasteMeNotSpec._IErroNegociacao erro, out WasteMeNotSpec._IOption<BigInteger> nidOpt)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroNegociacao.Default();
      nidOpt = WasteMeNotSpec.Option<BigInteger>.Default();
      WasteMeNotSpec._IErroNegociacao _0_diag;
      _0_diag = (this).DiagnosticoPropostaPreco(compradorId, aid, preco);
      if (!object.Equals(_0_diag, WasteMeNotSpec.ErroNegociacao.create_NgOk())) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroNegociacao _rhs1 = _0_diag;
        WasteMeNotSpec._IOption<BigInteger> _rhs2 = WasteMeNotSpec.Option<BigInteger>.create_None();
        ok = _rhs0;
        erro = _rhs1;
        nidOpt = _rhs2;
        return ;
      }
      nidOpt = WasteMeNotSpec.Option<BigInteger>.create_Some(this.proximaNegociacaoId);
      (this).negociacoes = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Update(this.negociacoes, this.proximaNegociacaoId, WasteMeNotSpec.Negociacao.create(this.proximaNegociacaoId, aid, compradorId, (Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,aid)).dtor_produtorId, (Dafny.Map<BigInteger, WasteMeNotSpec._IAnuncio>.Select(this.anuncios,aid)).dtor_precoCentimos, preco, compradorId, WasteMeNotSpec.EstadoNegociacao.create_Aberta()));
      (this).proximaNegociacaoId = (this.proximaNegociacaoId) + (BigInteger.One);
      bool _rhs3 = true;
      WasteMeNotSpec._IErroNegociacao _rhs4 = WasteMeNotSpec.ErroNegociacao.create_NgOk();
      WasteMeNotSpec._IOption<BigInteger> _rhs5 = nidOpt;
      ok = _rhs3;
      erro = _rhs4;
      nidOpt = _rhs5;
      return ;
    }
    public void EnviarContraproposta(Dafny.ISequence<Dafny.Rune> uid, BigInteger nid, BigInteger preco, out bool ok, out WasteMeNotSpec._IErroNegociacao erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroNegociacao.Default();
      WasteMeNotSpec._IErroNegociacao _0_diag;
      _0_diag = (this).DiagnosticoContraproposta(uid, nid, preco);
      if (!object.Equals(_0_diag, WasteMeNotSpec.ErroNegociacao.create_NgOk())) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroNegociacao _rhs1 = _0_diag;
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      WasteMeNotSpec._INegociacao _1_n;
      _1_n = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid);
      var _pat_let_tv0 = uid;
      var _pat_let_tv1 = preco;
      (this).negociacoes = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Update(this.negociacoes, nid, Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_1_n, _pat_let17_0 => Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_pat_let17_0, _2_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(WasteMeNotSpec.EstadoNegociacao.create_Contraproposta(), _pat_let18_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(_pat_let18_0, _3_dt__update_hestado_h1 => Dafny.Helpers.Let<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._INegociacao>(_pat_let_tv0, _pat_let19_0 => Dafny.Helpers.Let<Dafny.ISequence<Dafny.Rune>, WasteMeNotSpec._INegociacao>(_pat_let19_0, _4_dt__update_hultimoProponenteId_h1 => Dafny.Helpers.Let<BigInteger, WasteMeNotSpec._INegociacao>(_pat_let_tv1, _pat_let20_0 => Dafny.Helpers.Let<BigInteger, WasteMeNotSpec._INegociacao>(_pat_let20_0, _5_dt__update_hprecoPropostoCentimos_h1 => WasteMeNotSpec.Negociacao.create((_2_dt__update__tmp_h1).dtor_id, (_2_dt__update__tmp_h1).dtor_anuncioId, (_2_dt__update__tmp_h1).dtor_compradorId, (_2_dt__update__tmp_h1).dtor_produtorId, (_2_dt__update__tmp_h1).dtor_precoInicialCentimos, _5_dt__update_hprecoPropostoCentimos_h1, _4_dt__update_hultimoProponenteId_h1, _3_dt__update_hestado_h1))))))))));
      bool _rhs2 = true;
      WasteMeNotSpec._IErroNegociacao _rhs3 = WasteMeNotSpec.ErroNegociacao.create_NgOk();
      ok = _rhs2;
      erro = _rhs3;
      return ;
    }
    public void AceitarProposta(Dafny.ISequence<Dafny.Rune> uid, BigInteger nid, out bool ok, out WasteMeNotSpec._IErroNegociacao erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroNegociacao.Default();
      WasteMeNotSpec._IErroNegociacao _0_diag;
      _0_diag = (this).DiagnosticoAceitarProposta(uid, nid);
      if (!object.Equals(_0_diag, WasteMeNotSpec.ErroNegociacao.create_NgOk())) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroNegociacao _rhs1 = _0_diag;
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      WasteMeNotSpec._INegociacao _1_n;
      _1_n = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid);
      (this).negociacoes = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Update(this.negociacoes, nid, Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_1_n, _pat_let21_0 => Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_pat_let21_0, _2_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(WasteMeNotSpec.EstadoNegociacao.create_Aceite(), _pat_let22_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(_pat_let22_0, _3_dt__update_hestado_h1 => WasteMeNotSpec.Negociacao.create((_2_dt__update__tmp_h1).dtor_id, (_2_dt__update__tmp_h1).dtor_anuncioId, (_2_dt__update__tmp_h1).dtor_compradorId, (_2_dt__update__tmp_h1).dtor_produtorId, (_2_dt__update__tmp_h1).dtor_precoInicialCentimos, (_2_dt__update__tmp_h1).dtor_precoPropostoCentimos, (_2_dt__update__tmp_h1).dtor_ultimoProponenteId, _3_dt__update_hestado_h1))))));
      bool _rhs2 = true;
      WasteMeNotSpec._IErroNegociacao _rhs3 = WasteMeNotSpec.ErroNegociacao.create_NgOk();
      ok = _rhs2;
      erro = _rhs3;
      return ;
    }
    public void RejeitarProposta(Dafny.ISequence<Dafny.Rune> produtorId, BigInteger nid, out bool ok, out WasteMeNotSpec._IErroNegociacao erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroNegociacao.Default();
      WasteMeNotSpec._IErroNegociacao _0_diag;
      _0_diag = (this).DiagnosticoRejeitarProposta(produtorId, nid);
      if (!object.Equals(_0_diag, WasteMeNotSpec.ErroNegociacao.create_NgOk())) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroNegociacao _rhs1 = _0_diag;
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      WasteMeNotSpec._INegociacao _1_n;
      _1_n = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid);
      (this).negociacoes = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Update(this.negociacoes, nid, Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_1_n, _pat_let23_0 => Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_pat_let23_0, _2_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(WasteMeNotSpec.EstadoNegociacao.create_Rejeitada(), _pat_let24_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(_pat_let24_0, _3_dt__update_hestado_h1 => WasteMeNotSpec.Negociacao.create((_2_dt__update__tmp_h1).dtor_id, (_2_dt__update__tmp_h1).dtor_anuncioId, (_2_dt__update__tmp_h1).dtor_compradorId, (_2_dt__update__tmp_h1).dtor_produtorId, (_2_dt__update__tmp_h1).dtor_precoInicialCentimos, (_2_dt__update__tmp_h1).dtor_precoPropostoCentimos, (_2_dt__update__tmp_h1).dtor_ultimoProponenteId, _3_dt__update_hestado_h1))))));
      bool _rhs2 = true;
      WasteMeNotSpec._IErroNegociacao _rhs3 = WasteMeNotSpec.ErroNegociacao.create_NgOk();
      ok = _rhs2;
      erro = _rhs3;
      return ;
    }
    public void RetirarProposta(Dafny.ISequence<Dafny.Rune> compradorId, BigInteger nid, out bool ok, out WasteMeNotSpec._IErroNegociacao erro)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroNegociacao.Default();
      WasteMeNotSpec._IErroNegociacao _0_diag;
      _0_diag = (this).DiagnosticoRetirarProposta(compradorId, nid);
      if (!object.Equals(_0_diag, WasteMeNotSpec.ErroNegociacao.create_NgOk())) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroNegociacao _rhs1 = _0_diag;
        ok = _rhs0;
        erro = _rhs1;
        return ;
      }
      WasteMeNotSpec._INegociacao _1_n;
      _1_n = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid);
      (this).negociacoes = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Update(this.negociacoes, nid, Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_1_n, _pat_let25_0 => Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_pat_let25_0, _2_dt__update__tmp_h1 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(WasteMeNotSpec.EstadoNegociacao.create_Retirada(), _pat_let26_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(_pat_let26_0, _3_dt__update_hestado_h1 => WasteMeNotSpec.Negociacao.create((_2_dt__update__tmp_h1).dtor_id, (_2_dt__update__tmp_h1).dtor_anuncioId, (_2_dt__update__tmp_h1).dtor_compradorId, (_2_dt__update__tmp_h1).dtor_produtorId, (_2_dt__update__tmp_h1).dtor_precoInicialCentimos, (_2_dt__update__tmp_h1).dtor_precoPropostoCentimos, (_2_dt__update__tmp_h1).dtor_ultimoProponenteId, _3_dt__update_hestado_h1))))));
      bool _rhs2 = true;
      WasteMeNotSpec._IErroNegociacao _rhs3 = WasteMeNotSpec.ErroNegociacao.create_NgOk();
      ok = _rhs2;
      erro = _rhs3;
      return ;
    }
    public void CriarEncomendaNegociada(Dafny.ISequence<Dafny.Rune> compradorId, BigInteger nid, BigInteger qtdKg, out bool ok, out WasteMeNotSpec._IErroNegociacao erro, out WasteMeNotSpec._IOption<BigInteger> eidOpt, out WasteMeNotSpec._IOption<BigInteger> precoAcordadoOpt)
    {
      ok = false;
      erro = WasteMeNotSpec.ErroNegociacao.Default();
      eidOpt = WasteMeNotSpec.Option<BigInteger>.Default();
      precoAcordadoOpt = WasteMeNotSpec.Option<BigInteger>.Default();
      WasteMeNotSpec._IErroNegociacao _0_diag;
      _0_diag = (this).DiagnosticoEncomendaNegociada(compradorId, nid, qtdKg);
      if (!object.Equals(_0_diag, WasteMeNotSpec.ErroNegociacao.create_NgOk())) {
        bool _rhs0 = false;
        WasteMeNotSpec._IErroNegociacao _rhs1 = _0_diag;
        WasteMeNotSpec._IOption<BigInteger> _rhs2 = WasteMeNotSpec.Option<BigInteger>.create_None();
        WasteMeNotSpec._IOption<BigInteger> _rhs3 = WasteMeNotSpec.Option<BigInteger>.create_None();
        ok = _rhs0;
        erro = _rhs1;
        eidOpt = _rhs2;
        precoAcordadoOpt = _rhs3;
        return ;
      }
      WasteMeNotSpec._INegociacao _1_n;
      _1_n = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Select(this.negociacoes,nid);
      (this).negociacoes = Dafny.Map<BigInteger, WasteMeNotSpec._INegociacao>.Update(this.negociacoes, nid, Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_1_n, _pat_let27_0 => Dafny.Helpers.Let<WasteMeNotSpec._INegociacao, WasteMeNotSpec._INegociacao>(_pat_let27_0, _2_dt__update__tmp_h0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(WasteMeNotSpec.EstadoNegociacao.create_Encomendada(), _pat_let28_0 => Dafny.Helpers.Let<WasteMeNotSpec._IEstadoNegociacao, WasteMeNotSpec._INegociacao>(_pat_let28_0, _3_dt__update_hestado_h0 => WasteMeNotSpec.Negociacao.create((_2_dt__update__tmp_h0).dtor_id, (_2_dt__update__tmp_h0).dtor_anuncioId, (_2_dt__update__tmp_h0).dtor_compradorId, (_2_dt__update__tmp_h0).dtor_produtorId, (_2_dt__update__tmp_h0).dtor_precoInicialCentimos, (_2_dt__update__tmp_h0).dtor_precoPropostoCentimos, (_2_dt__update__tmp_h0).dtor_ultimoProponenteId, _3_dt__update_hestado_h0))))));
      BigInteger _4_eid;
      BigInteger _out0;
      _out0 = (this).CriarEncomendaPendente(compradorId, (_1_n).dtor_anuncioId, qtdKg, (_1_n).dtor_precoPropostoCentimos);
      _4_eid = _out0;
      bool _rhs4 = true;
      WasteMeNotSpec._IErroNegociacao _rhs5 = WasteMeNotSpec.ErroNegociacao.create_NgOk();
      WasteMeNotSpec._IOption<BigInteger> _rhs6 = WasteMeNotSpec.Option<BigInteger>.create_Some(_4_eid);
      WasteMeNotSpec._IOption<BigInteger> _rhs7 = WasteMeNotSpec.Option<BigInteger>.create_Some((_1_n).dtor_precoPropostoCentimos);
      ok = _rhs4;
      erro = _rhs5;
      eidOpt = _rhs6;
      precoAcordadoOpt = _rhs7;
      return ;
    }
  }
} // end of namespace WasteMeNotSpec
namespace _module {

} // end of namespace _module
class __CallToMain {
  public static void Main(string[] args) {
    Dafny.Helpers.WithHaltHandling(() => WasteMeNotSpec.__default._Main(Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.UnicodeFromMainArguments(args)));
  }
}
