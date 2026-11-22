# Bachelor Thesis

Basiert auf dem LaTeX-Template des Integrated Systems Laboratory (IIS), ETH Zürich.

## Struktur

```
thesis.tex          Hauptdatei: Deckblatt-Angaben + Reihenfolge der Kapitel
iisreport.cls       Dokumentklasse des IIS (nicht anfassen)
acronyms.tex        Abkürzungen  (\gls{handle} im Text)
references.bib      Literatur    (\cite{key} im Text)
frontmatter/        Abstract, Danksagung, Eigenständigkeitserklärung
chapters/           Ein File pro Kapitel; eingebunden ist zurzeit nur draft_proofs.tex (Roadmap + Resultatkapitel)
proofs/             Ein File pro Resultat, Vorlage: proofs/template.tex
proofs/appendix/    Beweise, deren Aussage im Kapitel steht (Anhang „Proofs“)
proofs/overview/    Overview am Ende eines Kapitels (far_fields.tex, near_fields.tex, sampling_of_far_fields.tex)
appendix/           Anhänge: proofs.tex (Beweise), throwaway.tex (Ablage)
throwaway/          Entfernte Beweisteile, eingebunden in appendix/throwaway.tex
figures/            Abbildungen (\includegraphics{name} ohne Pfad)
figures/logos/      ETH-Logo und Deckblatt-Bild
build/              Build-Output inkl. thesis.pdf (nicht versionieren)
```

## Kompilieren

```sh
make          # baut build/thesis.pdf
make watch    # baut bei jedem Speichern neu
make clean    # löscht den Build-Output
make thesis.zip  # Quellcode-Archiv für die Abgabe
```

In VS Code (LaTeX Workshop) baut Speichern automatisch; die Einstellungen
liegen in `.vscode/settings.json`, die latexmk-Konfiguration in `.latexmkrc`.

Fehler suchen: in `build/thesis.log` nach Zeilen beginnend mit `! ` suchen.

## Konventionen

- Labels: `ch:`, `sec:`, `fig:`, `tab:`, `eq:`, `app:` + kurzer Name
- Verweise mit `\cref{...}` / `\Cref{...}` (am Satzanfang)
- Platzhalter mit `\misspar{...}` erscheinen rot im PDF, bis sie ersetzt sind
- Ein Satz pro Zeile im `.tex`-Code (bessere Diffs)
- Beweise: `proofs/template.tex` nach `proofs/<NN>_<name>.tex` kopieren, mit
  `\input{proofs/<NN>_<name>}` im Kapitel einbinden; Lemma-Labels als `\label[lemma]{lem:...}`.
  Das Präfix `<NN>_` legt nur die Reihenfolge fest, die Überschrift kommt aus dem Feld `Title:`.
  Das Feld `Part:` im Kopf (Far Fields, Near Fields, Sampling of Far Fields, Description
  Complexity) gruppiert die Resultate: jeder Teil ist ein Kapitel, jedes Resultat eine Section darin.
  Die Roadmap am Anfang des Kapitels ist `figures/roadmap.tex` (von Hand gepflegt);
  ein neuer Beweis muss dort als Kasten ergänzt werden.
  Existiert `proofs/overview/<teil>.tex` (Teil klein, Leerzeichen als `_`), wird es am Ende
  des Kapitels eingebunden.
- Bekannte Resultate: Aussage bleibt in `proofs/<NN>_<name>.tex`, der Beweis kommt nach
  `proofs/appendix/<NN>_<name>.tex` und wird in `appendix/proofs.tex` eingebunden.
- „Löschen" heißt: in `appendix/throwaway.tex` (letztes Kapitel) verschieben, nicht entfernen.
