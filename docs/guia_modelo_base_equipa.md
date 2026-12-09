# Guia do Modelo Base Partilhado (`src/WasteMeNot.dfy`)

**Autor do modelo base:** Daniel Ribeiro (`daniel/uc01-criar-anuncio`)  
**Destinatários:** Simão Carvalho (UC10 — Avaliação de pessoas) e João Neto (UC15 — Negociar preço)  
**Regra arquitetural (Tutorial 3, Secção 3):** as três funcionalidades partilham um único modelo de dados centralizado na classe `WasteMeNot` dentro de `module WasteMeNotSpec` (`src/WasteMeNot.dfy`). Alterações a tipos ou a `Valid()` afetam todos os elementos — combinar antes de modificar.

---

## 1. Tipos de Domínio Já Definidos

| Tipo | Definição | Uso previsto |
| :--- | :--- | :--- |
| `UtilizadorId` | `string` | Identificador legível (`"antonio"`, `"teresa"`, `"rui"`). |
| `AnuncioId`, `EncomendaId`, `AvaliacaoId`, `NegociacaoId` | `int` | IDs gerados monotonicamente (`proximo*Id`), garantindo unicidade imediata no Z3. |
| `Timestamp` | `int` | Relógio lógico discreto em horas (`relogioAtual >= 0`). |
| `Centimos` | `int` | Valores monetários em cêntimos (`120` = `1,20 €`; `0` = oferta gratuita). |
| `Option<T>` | `None \| Some(value: T)` | Campos opcionais (ex.: `transportadorId`, campos do rascunho). |
| `Papel` | `Produtor \| Comprador \| Transporte` | Papéis de utilizador (UC13/UC14/UC10; `Transporte` = `Distribuidor` no DDD). |
| `EstadoConta` | `Ativa \| Suspensa` | Controlo de acesso / sessões ativas (BC8). |
| `EstadoAnuncio` | `PorEnviar \| Ativo \| Retirado \| Expirado` | Ciclo de vida do anúncio (BC1/BC7 — UC01). |
| `EstadoEncomenda` | `Pendente \| Confirmada \| Recusada \| Entregue \| Cancelada` | Ciclo de vida da encomenda (BC4 — D2). |
| `EstadoNegociacao` | `Aberta \| Contraproposta \| Aceite \| Rejeitada \| Retirada \| Encomendada` | Ciclo de vida da negociação (BC2 — UC15); distingue desistência, rejeição e conversão em encomenda. |
| `Utilizador` | `id`, `nome`, `papel`, `estadoConta`, `localQuinta`, `somaEstrelas`, `totalAvaliacoes` | `somaEstrelas` e `totalAvaliacoes` já preparam a média coerente de UC10 em aritmética inteira exata. |
| `Encomenda` | `id`, `anuncioId`, `compradorId`, `produtorId`, `transportadorId`, `qtdReservadaKg`, `precoAcordadoCentimos`, `estado` | Partilhada entre US-12 (UC01), UC10 (só avaliar após `Entregue`) e UC15 (preço acordado). |
| `Avaliacao` | `id`, `encomendaId`, `avaliadorId`, `avaliadoId`, `notaEstrelas`, `comentario` | Pronta para UC10 (Simão). |
| `Negociacao` | `id`, `anuncioId`, `compradorId`, `produtorId`, `precoInicialCentimos`, `precoPropostoCentimos`, `ultimoProponenteId`, `estado` | Pronta para UC15 (João). |

---

## 2. Predicados de Negócio Partilhados

Os predicados abaixo são compiláveis (não-`ghost`) e podem ser invocados tanto nos contratos (`requires`/`ensures`/`Valid()`) como na implementação (`if`):

- **UC01 (Daniel):** `ProdutoValido`, `QuantidadeValida`, `PrecoValido`, `EOfertaGratuita`, `DataLimiteValida`, `ModoRecolhaValido`, `TaxaEntregaValida`, `RascunhoCompletoEValido`, `AnuncioVisivelACompradores`, `EncomendaAtiva`, `ProdutorAutenticado`, `TemEncomendasAtivas`.
- **UC10 (Simão):**
  - `NotaEstrelasValida(nota: int)` — `1 <= nota <= 5`.
  - `ParticipouNaEncomenda(uid: UtilizadorId, e: Encomenda)` — verifica se `uid` é `compradorId`, `produtorId` ou `transportadorId.value`.
- **UC15 (João):**
  - `NegociacaoAberta(n: Negociacao)` — `n.estado == Aberta || n.estado == Contraproposta`.
  - `PrecoValido(p: Centimos)` — `p >= 0` (alinhado com D2 US-28.5 e BC2 DDD `precoProposto >= 0`; se em UC15 decidirem exigir preço estritamente positivo `> 0`, basta adicionar um predicado `PrecoNegociacaoValido(p) { p > 0 }` sem enfraquecer `[I9]`).
  - `JaExisteNegociacaoAberta(anuncioId, compradorId)` — impede duas negociações abertas para o mesmo par.

---

## 3. Invariantes Já Estabelecidos em `ghost predicate Valid()`

Todos os métodos adicionados a `WasteMeNot` devem assumir `requires Valid()` e restabelecer `ensures Valid()`.

- **`[I1]`** Relógio e contadores `>= 0`.
- **`[I2]` (utilizadores e média de estrelas — UC10):** `u.id == uid`, `u.totalAvaliacoes >= 0` e `u.totalAvaliacoes <= u.somaEstrelas <= 5 * u.totalAvaliacoes` (garante média em `[1, 5]` sempre que `totalAvaliacoes > 0`).
- **`[I3]` (sessões — UC14):** só contas registadas e `Ativa` podem estar em `sessoesAtivas`.
- **`[I4]` e `[I5]` (anúncios — UC01):** integridade dos anúncios, `0 <= qtdDisponivelKg <= quantidadeInicialKg`, `precoCentimos >= 0`, nenhum anúncio `Ativo` está expirado (`disponivelAte > relogioAtual`), e bijeção sem duplicados com `ordemAnuncios`.
- **`[I6]` (rascunhos — UC01):** campos já preenchidos em `rascunhos` são válidos.
- **`[I7]` (encomendas — base):** referências válidas, `qtdReservadaKg > 0`, `precoAcordadoCentimos >= 0`.
- **`[I8]` (avaliações — UC10):** toda a avaliação em `avaliacoes` tem `1 <= notaEstrelas <= 5`, referencia uma `Encomenda` no estado `Entregue`, tem `avaliadorId != avaliadoId`, ambos participaram na encomenda, e não há duplicado `(encomendaId, avaliadorId, avaliadoId)`.
- **`[I9]` (negociações — UC15):** preços `>= 0`, `ultimoProponenteId` pertence ao comprador ou produtor do anúncio, e existe **no máximo uma negociação aberta** (`Aberta` ou `Contraproposta`) por par `(anuncioId, compradorId)`.

---

## 4. Como Estender para UC10 e UC15 (Preparação da Fusão Final)

1. **Simão (UC10):**
   - Adicionar métodos na secção `5` de `WasteMeNot` (ex.: `MarcarEncomendaConfirmada`, `MarcarEncomendaEntregue`, `AvaliarParticipante`, função de consulta da média inteira/arredondada ou par `(somaEstrelas, totalAvaliacoes)`).
   - Preservar condições de fronteira (*frame conditions*): `anuncios == old(anuncios)`, `ordemAnuncios == old(ordemAnuncios)`, `rascunhos == old(rascunhos)`, `negociacoes == old(negociacoes)`, `relogioAtual == old(relogioAtual)`.
   - Adicionar testes BDD executáveis `Test_UC10_*` e invocá-los em `Main()`.

2. **João (UC15):**
   - Métodos implementados na secção `5` de `WasteMeNot`: `ProporPreco`, `EnviarContraproposta`, `AceitarProposta`, `RejeitarProposta`, `RetirarProposta` e `CriarEncomendaNegociada`.
   - Todas as operações exigem sessão iniciada. Só o participante oposto ao último proponente pode responder; entradas rejeitadas preservam o estado.
   - `CriarEncomendaNegociada` só avança após aceite, reserva stock, fixa `precoAcordadoCentimos` ao valor aceite, devolve esse preço e encerra negociação como `Encomendada` para evitar encomendas duplicadas.
   - Funções `Diagnostico*` definem resultados de sucesso/erro usados nos contratos, para que testes provem também erros específicos e sucesso quando todas as regras passam.
   - `Retirada` representa desistência do comprador; `Rejeitada` representa rejeição do produtor.
   - Testes BDD executáveis `Test_UC15_*` cobrem proposta, contraproposta dos dois lados, aceite, rejeição, desistência, preço inválido, turno, sessão e encomenda ao preço acordado/listado. São invocados em `Main()`.

3. **Integração final (Daniel — «Juntar tudo e verificar»):**
   - UC10 e UC15 partilham este ficheiro e o mesmo `Valid()`. Verificar a integração completa com `dafny verify src/WasteMeNot.dfy` e executar os cenários com `dafny run src/WasteMeNot.dfy`.
