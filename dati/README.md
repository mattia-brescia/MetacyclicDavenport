# Archivio dei calcoli

Ogni voce è una cartella `dati/<id>/` con i file calcolati e una scheda `scheda.json` (comando, impronte dei sorgenti e degli ingressi, costo, status, impronte delle uscite). I file grandi restano fuori da git; schede, `INDICE.jsonl` e questa tabella si versionano. Strumento: `archivio.py` (`cerca`, `esegui`, `registra`, `controlla`, `indice`); regola: istruzioni globali, «Calcoli: non rifarli».

<!-- indice: inizio -->
| voce | che cosa | file (righe) | CPU | status |
|---|---|---|---|---|
| `2026-12-27-audit-indipendente` | Prove dell'auditor sul commit f226bcd: comparator e lake check sulla libreria intatta e su ventuno copie alterate (mk.py), check.sh, impronte; costanti ricalcolate per esaustione dalle definizioni dell'articolo (brute*.py); enunciati riscritti (Indep.lean); assiomi di tutte le dichiarazioni (AllAxioms.lean) | `AllAxioms.lean` (28); `Indep.lean` (252); `K0.lean` (25); `K1.lean` (13); … (103 file) | 2.7 h | prove dell'auditor; referto in Audit/reports/2026-12-27_audit.md |
| `2026-12-27-costanti-gruppi-piccoli` | Costanti di gruppi piccoli per esaustione: d, s_{<=n}, f di G(m,n,lambda) con azione fedele (brute); d+1 e D_ord di 13 gruppi non abeliani di ordine al più 16 (dord); LA e LA_s, e loro alterazioni, nel gruppo di ordine 6 (lamut) | `brute.py` (96); `brute.txt` (20); `dord.py` (74); `dord.txt` (13); … (6 file) | 3 s | calcolo esatto (programma unico) |
| `2026-12-27-mutazioni-definizioni` | Prova per mutazione di Tests/SemanticChecks.lean: 42 modifiche delle definizioni congelate, una alla volta; il file di prova, invariato, deve smettere di compilare | `mutate.log` (44); `mutate.py` (114); `mutate_main.log` (10) | 950 s | 42 modifiche su 42 respinte |
| `2026-12-27-sabotaggi` | Prova della procedura di verifica: venti alterazioni della libreria, del lakefile e delle liste, una alla volta (quelle del primo audit); per ciascuna, quali controlli la notano | `sabotage.txt` (21); `stderr.txt` (0); `stdout.txt` (0) | 620 s | prova su copie, eseguita sul commit 0041fbf |
<!-- indice: fine -->
