# Bachelor Thesis

Basiert auf dem LaTeX-Template des Integrated Systems Laboratory (IIS), ETH Zürich.

## Struktur

```
thesis.tex          Hauptdatei: Deckblatt-Angaben + Reihenfolge der Kapitel
iisreport.cls       Dokumentklasse des IIS (nicht anfassen)
acronyms.tex        Abkürzungen  (\gls{handle} im Text)
references.bib      Literatur    (\cite{key} im Text)
frontmatter/        Abstract, Danksagung, Eigenständigkeitserklärung
chapters/           Ein File pro Kapitel (01_introduction.tex, ...)
proofs/             Ein File pro Beweis/Rechenblock, Vorlage: proofs/template.tex
appendix/           Anhänge (Aufgabenstellung, ...)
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
  Das Präfix `<NN>_` legt nur die Reihenfolge im Anhang „Draft Proofs" fest.
  Das Feld `Part:` im Kopf (Far field, Near field, Approximation) gruppiert die
  Beweise: jeder Teil ist eine Section, jeder Beweis eine Subsection darin.
  Die Roadmap am Anfang des Anhangs ist `figures/roadmap.tex` (von Hand gepflegt);
  ein neuer Beweis muss dort als Kasten ergänzt werden.
