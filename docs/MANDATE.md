# Mandate of the author, 27 December 2026

The instructions of the author to the agents, in Italian, in the version edited by the author for publication.

---

PROGETTO DAVENPORT LEAN
1. Obiettivo scientifico
Voglio avviare un progetto di formalizzazione matematica in Lean 4 del mio articolo Bass' conjecture and the multiwise Davenport constants of split metacyclic groups (Mattia Brescia, arXiv:2612.37532).
L'obiettivo primario è ottenere una formalizzazione integrale, verificabile indipendentemente e priva di lacune, del Teorema principale (`thm:main`), che risolve la parte relativa alla piccola costante di Davenport della congettura di Bass e la estende a tutte le costanti multiwise.
L'obiettivo secondario è formalizzare `thm:one-faithful-prime` e i relativi risultati sulle sottosequenze product-one corte.
L'obiettivo di lungo periodo è costruire una libreria matematica generale sulla combinatoria dei gruppi finiti non-abeliani.
Non voglio una semplice trascrizione del paper in Lean: voglio un'infrastruttura matematica ben progettata, modulare, rigorosa, documentata e riutilizzabile.
2. Fonti e perimetro del lavoro
La fonte matematica principale è il sorgente `Bass_multiwise.tex` (disponibile anche come `01_Bass_multiwise.tex`).
Individualo nel materiale a tua disposizione e verifica a quale versione pubblica dell'articolo corrisponde. Conservane una copia immutabile, registrando versione, provenienza e hash SHA-256.
Leggi integralmente il paper, comprese le dimostrazioni, le definizioni e i riferimenti bibliografici pertinenti.
Non modificare il sorgente originale del paper né il repository della ricerca matematica.
Se durante la formalizzazione emerge una difficoltà matematica sostanziale nel paper, analizzala e segnalala precisamente, indicando la label LaTeX, il passaggio problematico e la natura dell'ostacolo. Non modificare silenziosamente gli enunciati per aggirarla.
3. Ambiente di lavoro
Predisponi un repository Git autonomo, denominato `DavenportLean`, inizialmente locale e privato.
Verifica e configura gli strumenti necessari:

* Lean 4;
* Mathlib;
* Lake ed Elan;
* gli strumenti ufficiali per la formalizzazione assistita da agenti Lean;
* Lean LSP MCP, se disponibile e compatibile;
* Lean Blueprint;
* Comparator o uno strumento equivalente per il controllo indipendente delle formalizzazioni;
* una configurazione riproducibile di continuous integration.

Consulta la documentazione ufficiale aggiornata per installazione, configurazione e compatibilità. Non presumere che i comandi o le versioni che conosci siano ancora attuali.
Fissa una versione precisa di Lean e un commit preciso di Mathlib. Evita aggiornamenti automatici delle dipendenze durante il progetto.
Privilegia Mathlib e librerie affidabili già esistenti rispetto alla duplicazione di risultati disponibili.
Non pubblicare il repository, non creare release pubbliche e non effettuare push verso repository remoti senza la mia autorizzazione.
4. Architettura matematica
Progetta una struttura modulare, indicativamente:

```
DavenportLean/
  Davenport/
    Sequences/
    Invariants/
    Additive/
    Transfer/
    Metacyclic/
    Frobenius/
    Primary/
    Bass/
  Challenge/
  Tests/
  Audit/
  blueprint/
  sources/
  CLAUDE.md
  AGENTS.md
  PLAN.md
  STATUS.md
  DEPENDENCIES.md
  DECISIONS.md
  README.md
  Showcase.lean
  lakefile.toml
  lean-toolchain
  lake-manifest.json
```

La struttura è indicativa: puoi migliorarla sulla base dell'architettura matematica effettiva.
Le definizioni fondamentali devono riguardare gruppi finiti arbitrari, non soltanto gruppi metaciclici.
In particolare, progetta attentamente:

* sequenze come multinsiemi di elementi;
* rappresentazioni indicizzate delle occorrenze;
* sottosequenze e famiglie di sottosequenze disgiunte;
* prodotti ottenibili mediante tutti i possibili ordinamenti;
* sottosequenze product-one non vuote;
* blocchi con prodotto in un sottogruppo;
* immagini di sequenze mediante omomorfismi;
* costanti di Davenport small e multiwise;
* invarianti di estrazione corta;
* invarianza rispetto agli isomorfismi.

Valuta l'opportunità di utilizzare internamente rappresentazioni indicizzate delle occorrenze, dimostrando però la loro equivalenza con le definizioni mediante multinsiemi adottate nel paper.
Non confondere il prodotto di una lista con il prodotto di una sequenza non ordinata.
Non assumere commutatività se il gruppo non è abeliano.
Non confondere la piccola costante di Davenport, la sua versione aumentata di uno e la grande costante di Davenport.
Presta particolare attenzione ai casi banali, ai parametri positivi, alle sottrazioni sui naturali, alle sequenze vuote e alle condizioni di finitezza.
Per i gruppi metaciclici rispetta esattamente la convenzione del paper:
$y^x=x^{-1}yx=y^\lambda$.
Se la rappresentazione naturale in Mathlib utilizza la convenzione opposta, dimostra esplicitamente la corrispondenza.
Evita di restringere la generalità degli strumenti per facilitare una singola dimostrazione.
5. Congelamento degli enunciati e verifica semantica
Adotta un'architettura Challenge/Solution o equivalente.
Prima di formalizzare le dimostrazioni, individua e sottoponi a un controllo semantico indipendente le definizioni fondamentali e gli enunciati principali.
Il controllo deve verificare che gli enunciati Lean corrispondano esattamente a quelli del paper, senza ipotesi aggiuntive, conclusioni indebolite o definizioni degeneri.
Registra le versioni degli enunciati approvati mediante commit Git.
I formalizzatori non devono poter modificare unilateralmente questi enunciati o le definizioni da cui dipendono.
Ogni modifica sostanziale deve essere motivata, registrata e sottoposta a un nuovo controllo.
Particolare attenzione va prestata al fatto che la fedeltà dell'azione modulo $n$ non equivale alla fedeltà dell'azione modulo ogni primo divisore di $n$.
L'enunciato finale deve comprendere tutti i casi del teorema originale, inclusi quelli non coprimi.
6. Grafo delle dipendenze
Costruisci un grafo completo delle dipendenze matematiche di `thm:main` e `thm:one-faithful-prime`.
Per ogni nodo registra:

* label LaTeX;
* enunciato matematico;
* nome della dichiarazione Lean;
* dipendenze dirette;
* dipendenze esterne;
* modulo assegnato;
* stato della formalizzazione;
* stato del controllo semantico;
* eventuali ostacoli.

Distingui i risultati indispensabili per i teoremi principali da quelli accessori.
Individua tutti i risultati esterni effettivamente utilizzati nelle dimostrazioni, fra cui Cauchy–Davenport, Kneser, Kemperman–Scherk, Erdős–Ginzburg–Ziv, Chevalley–Warning e il risultato di Grynkiewicz–Marchan–Ordaz utilizzato in `prop:concentration`.
Verifica concretamente quali siano già formalizzati, con quali ipotesi e in quali versioni delle librerie.
Non classificare un risultato come disponibile soltanto perché esiste un teorema Lean dal nome simile.
Se un risultato esterno manca, cerca prima una formalizzazione affidabile compatibile, poi valuta la possibilità di formalizzare soltanto la versione effettivamente necessaria.
Evita generalizzazioni onerose che non servono alla matematica del progetto.
7. Organizzazione degli agenti
Utilizza Claude Code come orchestratore di un progetto multi-agente.
Predisponi ruoli distinti:
Orchestratore: coordina dipendenze, assegnazioni, integrazione, stati e priorità.
Architetto Lean: progetta e consolida le definizioni e le interfacce matematiche comuni.
Formalizzatori: implementano i risultati assegnati, utilizzando sistematicamente il feedback del compilatore e del Lean LSP.
Specialista Mathlib: individua risultati già formalizzati e risolve problemi di interoperabilità.
Referee semantici: confrontano gli enunciati Lean con la matematica originale, indipendentemente dagli agenti che li hanno scritti.
Auditor: controllano assiomi, dipendenze, integrità degli enunciati e riproducibilità.
Inizialmente impiega pochi agenti sulle definizioni fondamentali. Una volta stabilizzate le interfacce, aumenta il parallelismo, orientativamente a 4–8 formalizzatori simultanei, adattandolo alle risorse disponibili.
Utilizza branch e Git worktree separati per i moduli indipendenti.
Non consentire modifiche concorrenti non coordinate alle definizioni centrali.
Sfrutta ampiamente i limiti di utilizzo disponibili, ma privilegia sempre il progresso matematico verificato rispetto alla quantità di codice prodotto.
Prepara inoltre rapporti che possano essere sottoposti a un audit indipendente mediante Codex o altri revisori.
8. Prima fase operativa: fondamenta e progetto pilota
Avvia subito il lavoro effettivo.
Dopo la configurazione dell'ambiente e la ricognizione delle dipendenze, formalizza le definizioni fondamentali e i seguenti risultati del paper:

1. `eq:intro-lower`: minorante generale.
2. `eq:cyclic-multiwise`: costanti multiwise dei gruppi ciclici.
3. `lem:inductive-short-packing`: principi induttivi e di trasferimento.
4. `lem:block-insertion`: lemma delle inserzioni.

Il quarto risultato è particolarmente importante: rappresenta uno degli strumenti matematici centrali del progetto e deve essere formalizzato in una forma riutilizzabile.
In parallelo, avvia il lavoro sulle dipendenze esterne più difficili, soprattutto quando la loro formalizzazione è indipendente dalle scelte specifiche sulle sequenze non-abeliane.
Il progetto pilota deve produrre codice Lean effettivamente compilato e verificato, non soltanto definizioni provvisorie, pseudocodice o un piano.
Al termine, valuta la qualità dell'architettura, il tempo effettivamente impiegato, i problemi incontrati e la strategia migliore per completare il paper.
Non considerare il completamento del pilot come il termine del mandato.
9. Sviluppo sistematico della formalizzazione
Prosegui, rispettando le dipendenze effettive, attraverso i seguenti nuclei matematici:

* struttura dei gruppi metaciclici split e dei sottogruppi coordinati;
* trasferimento attraverso sottogruppi normali e quozienti;
* teoria dei gruppi di Frobenius con nucleo di ordine primo;
* insiemi di prodotti, somme parziali e inserzioni;
* concentrazione e `thm:phase-lemma`;
* estrazione corta nel caso di nucleo di ordine primo;
* alternative locali;
* trasferimento a due sottogruppi normali;
* filtrazioni pesate delle algebre di gruppo;
* caso primario;
* completamento nei normali ciclici;
* riduzioni e argomenti residui;
* teoremi principali.

Organizza l'ordine preciso a partire dal grafo delle dipendenze, evitando di seguire rigidamente l'ordine delle pagine.
Non imporre la formalizzazione di tutti i corollari accessori prima di avere completato la catena necessaria ai risultati principali.
Se una dipendenza particolarmente difficile blocca un modulo, registra l'ostacolo e fai avanzare contemporaneamente tutti gli altri moduli indipendenti.
10. Standard inderogabili di correttezza
Il criterio finale non è che il codice sembri matematicamente convincente, ma che sia verificato dal kernel di Lean e corrisponda esattamente al teorema originale.
Nella formalizzazione finale non sono ammessi:

* `sorry` o `admit`;
* `sorryAx` nelle dipendenze;
* assiomi matematici aggiuntivi;
* teoremi esterni semplicemente postulati;
* modifiche non autorizzate degli enunciati;
* definizioni costruite ad hoc per rendere banalmente vero un risultato;
* dipendenze circolari;
* meccanismi che introducano assiomi non autorizzati o aggirino il controllo del kernel.

Gli eventuali placeholder temporanei devono essere confinati in moduli esplicitamente provvisori. Nessun risultato che dipenda da essi può essere classificato come completamente verificato.
Utilizza `#print axioms` per controllare le dipendenze transitive dei teoremi principali.
La base assiomatica ammessa per il risultato finale è costituita esclusivamente dai consueti assiomi fondazionali `propext`, `Classical.choice` e `Quot.sound`, o da un loro sottoinsieme.
Predisponi anche controlli indipendenti mediante Comparator, se utilizzabile per questa struttura di progetto, o mediante uno strumento equivalente.
Un `lake build` riuscito non è, da solo, una certificazione sufficiente.
Le verifiche computazionali di esempi finiti sono utili per testare le definizioni e individuare errori, ma non sostituiscono le dimostrazioni generali.
È invece pienamente ammesso l'impiego di tattiche Lean certificate per aritmetica, algebra e passaggi dimostrativi ordinari.
11. Gestione dello stato e della documentazione
Mantieni costantemente aggiornati:

* `CLAUDE.md` e `AGENTS.md`: regole permanenti del progetto;
* `PLAN.md`: piano operativo e priorità;
* `STATUS.md`: stato effettivo del lavoro;
* `DEPENDENCIES.md`: dipendenze interne ed esterne;
* `DECISIONS.md`: decisioni architetturali e matematiche;
* Lean Blueprint: corrispondenza fra il paper e la formalizzazione.

Utilizza stati rigorosamente distinti:

* NOT STARTED;
* STATEMENT DRAFTED;
* STATEMENT REVIEWED;
* IN PROGRESS;
* COMPILED WITH PLACEHOLDERS;
* KERNEL VERIFIED;
* SEMANTICALLY REVIEWED;
* FULLY VERIFIED;
* BLOCKED.

La promozione a FULLY VERIFIED richiede la compilazione, il controllo transitivo degli assiomi, il controllo semantico indipendente e l'assenza di dipendenze non verificate.
Registra per ogni risultato significativo il commit Git, la label del paper, il nome Lean e l'esito dei controlli.
Non misurare il progresso soltanto mediante il numero di file, righe di codice o dichiarazioni compilate. Misuralo soprattutto mediante le dipendenze matematiche effettivamente chiuse.
Conserva una cronologia trasparente dei contributi degli agenti e delle decisioni dell'autore.
12. Prodotto finale
Il progetto dovrà essere predisposto per una futura diffusione scientifica e comprendere:

1. Una libreria Lean autonoma, documentata e riproducibile.
2. Una formalizzazione integrale dei teoremi principali.
3. Un Lean Blueprint navigabile, con i collegamenti agli enunciati e alle dimostrazioni.
4. Un file `Showcase.lean` che importi i risultati e mostri gli enunciati principali e la loro base assiomatica.
5. Una tabella di corrispondenza tra le label LaTeX e le dichiarazioni Lean.
6. Una procedura di verifica indipendente a partire da un checkout pulito.
7. Un rapporto matematico e tecnico finale.
8. Una dichiarazione accurata sull'impiego dell'IA nella formalizzazione.
9. Una separazione chiara dei moduli generali che potrebbero essere successivamente proposti per l'integrazione in Mathlib.

Tieni presente che il repository potrà essere utilizzato per accompagnare l'articolo originale, per una release scientifica archiviata con DOI, per eventuali contributi autonomi sulla formalizzazione e, soprattutto, come base del mio successivo lavoro matematico.
13. Autonomia operativa
Hai un mandato operativo, non soltanto consultivo.
Comincia immediatamente predisponendo il repository, verificando l'ambiente e leggendo il paper. Costruisci il grafo delle dipendenze, definisci l'architettura, avvia gli agenti e procedi con le prime formalizzazioni reali.
Non fermarti per chiedermi approvazioni su decisioni tecniche ordinarie, organizzazione dei file, scelta delle tattiche o assegnazione dei compiti.
Chiedi il mio intervento soltanto quando:

* emerge un possibile errore matematico sostanziale;
* occorre modificare un enunciato o una definizione fondamentale già approvata;
* si prospetta una modifica rilevante della strategia dimostrativa originale;
* serve una decisione sulla pubblicazione o sulla condivisione esterna del lavoro.

Non aspettare una mia ulteriore autorizzazione per passare dalla pianificazione all'esecuzione.
Sfrutta le risorse computazionali e i limiti di utilizzo disponibili per portare avanti il progetto in modo sistematico, anche attraverso successive sessioni.
Prima di concludere ogni sessione, consolida i risultati effettivamente ottenuti, esegui i controlli, crea i commit appropriati e documenta esattamente il punto da cui riprendere.
L'obiettivo non è produrre rapidamente una grande quantità di codice Lean. L'obiettivo è ottenere una formalizzazione matematicamente fedele, integralmente verificata e scientificamente utile, destinata a diventare una base stabile per la ricerca futura.
AVVIA IL PROGETTO.
