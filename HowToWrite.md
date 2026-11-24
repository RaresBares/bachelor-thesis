# How To Write

Schreibregeln für die Thesis, nach dem Feedback des Supervisors (22.11.2026 und 24.11.2026).
Referenzumsetzung: Abschnitt 1.8 (auf dem Branch `formal-rewrite` 2.8), `proofs/08_EllipsoidEntropy.tex`.
Die alte, informelle Fassung von 1.8 liegt zum Vergleich in `throwaway/08_EllipsoidEntropy_informal.tex`.

## 0. Referenzseite: Seite 36 (Anfang von Abschnitt 2.8)

Seite 36 der Thesis (Branch `formal-rewrite`, `proofs/08_EllipsoidEntropy.tex`, Zeilen 42 bis 83) ist der Maßstab. Jeder Abschnitt wird so geschrieben wie diese Seite. Ihr Aufbau:

**Abschnittseinleitung, höchstens drei Sätze, ohne Vorschau auf den Aufbau.**
1. „As shown in Corollary 2.10, the set $\mathcal{K}$ of far fields (Definition 1.24) induced by current densities $\mathbf{J} \in \mathcal{B}$ (Definition 1.4) is an ellipsoid in the far-field space $\mathcal{H}_\infty$ (Definition 1.6).“ Ein früheres Ergebnis wird mit „As shown in …“ eingeleitet, und hinter jedem Objekt steht in Klammern seine Definition.
2. „Furthermore, as shown in Theorem 2.8, its semi axes are …“ Ein zweites Ergebnis wird mit „Furthermore, as shown in …“ angeschlossen.
3. „This section quantifies …“ Das Ziel steht in Worten, ohne Symbole und Begriffe, die erst später kommen.

**Unterabschnitt „Notation“, ohne Nummer.**
Er legt nur Bezeichnungen fest, je eine Sorte pro Satz, im Passiv: „Throughout this section, $\mathcal{H}$ denotes a Hilbert space with …“, „The set of positive integers is denoted by $\mathbb{N}$, …“, „For $\ell \in \mathbb{N}$, the set of binary strings of length $\ell$ is denoted by $\{0,1\}^\ell$.“ Mengen, von denen Definitionen abhängen, stehen hier nicht.

**Nummerierter Unterabschnitt (2.8.1) mit Titel in Title Case.**

**Vor jeder Definition zwei Sätze.**
1. Was die Definition einführt und was sie damit festlegt: „The following definition introduces binary encoders and decoders and thereby specifies what it means that an element of a nonempty subset of $\mathcal{H}$ is encoded by $\ell \in \mathbb{N}$ bits.“
2. Woher sie stammt: Originalarbeit und die Arbeit, deren Form benutzt wird, mit genauer Stelle: „It follows Donoho [1] and Grohs [2] and is stated in the form given by Elbrächter et al. [3, Definition IV.1].“

**Die Definition selbst.**
- Erster Satz: die Objekte, von denen sie abhängt: „Let $\mathcal{C} \subseteq \mathcal{H}$ be nonempty.“
- Jeder weitere Satz definiert genau einen Begriff. Er beginnt mit dem Quantor und der Menge der freien Größe („For $\ell \in \mathbb{N}$, …“, „For $\varepsilon \in \mathbb{R}_{>0}$, …“), nennt den Begriff in Worten („the sets of binary encoders and binary decoders of length $\ell$ are“, „a pair … achieves uniform error $\varepsilon$ over $\mathcal{C}$ if“, „the minimax code length of $\mathcal{C}$ is the smallest length $\ell \in \mathbb{N}$ for which such a pair exists,“) und leitet ohne Doppelpunkt in eine nummerierte Formel mit `\define` über.
- Die Formel steht abgesetzt und endet mit Satzzeichen. Im Fließtext stehen nur Symbole und Zugehörigkeiten wie $(E,D) \in \mathfrak{E}^\ell \times \mathfrak{D}^\ell$, keine Ungleichungen, Brüche oder Summen.
- Randfälle direkt danach im selben Satz: „and $L(\varepsilon,\mathcal{C}) := \infty$ if no such pair exists for any $\ell \in \mathbb{N}$.“

**Lemmas, Sätze und Korollare** führen ebenso alle ihre Objekte selbst ein („Let $\mathcal{C} \subseteq \mathcal{H}$ be nonempty and compact and let $\varepsilon \in \mathbb{R}_{>0}$. Then“), statt sich auf eine Festlegung weiter oben zu verlassen.

**Satzbau überall:** ein Satz pro Zeile im Quelltext, kurze Aussagesätze im Präsens, kein „we“, das Objekt als Subjekt. Jede Behauptung wird im selben oder im nächsten Satz begründet.

Gerüst in LaTeX:

```latex
As shown in \cref{<Ergebnis>}, <Objekt> (\cref{<Definition>}) <Eigenschaft>.
Furthermore, as shown in \cref{<Ergebnis>}, <weitere Eigenschaft> (\cref{<Definition>}).
This section <Ziel in Worten>.

\subsection*{Notation}

Throughout this section, <Symbol> denotes <Objekt>.
The <Menge> is denoted by <Symbol>.

\subsection{<Titel in Title Case>}

The following definition introduces <Begriffe> and thereby specifies <was damit festgelegt ist>.
It follows <Original> \cite{...} and is stated in the form given by <Autor> et al.\ \cite[<Stelle>]{...}.

\begin{definition}[<Name in Title Case>]
\label{def:<Name>}
Let <Objekt> be <Eigenschaft>.
For <Größe> \in <Menge>, the <Begriff> is
\begin{equation}
  <Symbol> \define <Formel>.
  \label{eq:<Name>}
\end{equation}
\end{definition}
```

## 1. Titel in Title Case

Alle Titel stehen in Title Case: Kapitel, Abschnitte, Unterabschnitte, die Namen von Definitionen, Lemmas, Sätzen und Korollaren, die Zwischenüberschriften in Beweisen (`\proofstep`) und die Kästen im Roadmap-Bild.
Bei den automatisch erzeugten Abschnitten steht der Titel im Feld `Title:` im Kopf der Datei.

Groß geschrieben werden das erste und das letzte Wort sowie alle Substantive, Verben, Adjektive, Adverbien und Pronomen.
Klein bleiben Artikel (a, an, the), kurze Präpositionen (of, in, on, for, to, by, at, from, with) und Konjunktionen (and, or, but, nor).
Bei Bindestrichwörtern werden beide Teile groß geschrieben.

| Falsch | Richtig |
| --- | --- |
| Bits and balls | Bits and Balls |
| Code length and metric entropy of an ellipsoid | Code Length and Metric Entropy of an Ellipsoid |
| Bounds for the far-field singular values | Bounds for the Far-Field Singular Values |
| `\begin{lemma}[Upper bound on the code length]` | `\begin{lemma}[Upper Bound on the Code Length]` |

Bildunterschriften sind Sätze und keine Titel, sie bleiben in normaler Schreibweise.

Unterabschnitte mit Inhalt sind nummeriert (`\subsection{Bits and Balls}` ergibt 1.8.1).
Nur der Unterabschnitt „Notation“ am Anfang eines Abschnitts bleibt ohne Nummer (`\subsection*{Notation}`).

## 2. Lesen wie ein Computer: erst definieren, dann benutzen

Der Text wird von oben nach unten gelesen, und an jeder Stelle darf nur vorkommen, was vorher eingeführt wurde.

- Jedes Symbol wird bei seinem ersten Auftreten eingeführt, mit Quantor und Menge.
  Also `For $\ell \in \mathbb{N}$` und `Let $\varepsilon \in \mathbb{R}_{>0}$`, nie ein nacktes `$\ell$` oder `$\varepsilon$`.
  Eine Ungleichung allein reicht nicht: `Let $\varepsilon > 0$` sagt nicht, aus welcher Menge `$\varepsilon$` kommt.
  Bei zweiseitigen Schranken: `Let $\varepsilon \in \mathbb{R}$ with $0 < \varepsilon < \sigma_1$`.
- Jeder Fachbegriff wird definiert, bevor er benutzt wird, und zwar in einer `definition`-Umgebung oder in einem eigenen Satz.
  Ein Begriff wird nicht nebenbei in einem Nebensatz getauft.
- Arbeiten wie in einem Mathe-Skript: Jedes Objekt, mit dem die Thesis arbeitet (Räume, Mengen wie die Menge der Ströme `$\unitball$` oder die Menge der Fernfelder `$\farset$`, Operatoren), steht in einer nummerierten Definition (Definition 1.x), deren Zutaten vorher definiert sind. Der Fließtext motiviert und verbindet nur.
- Ein Abschnitt beginnt nach der Einleitung mit einem unnummerierten Unterabschnitt „Notation“ (nicht „Conventions“), der nur Bezeichnungen festlegt (Raum, Norm, `$\mathbb{N}$`, `$\log$`).
- Eine Menge, von der eine Definition oder Aussage abhängt, wird in dieser eingeführt (`Let $\mathcal{C} \subseteq \mathcal{H}$ be nonempty.`), nicht nur in der Notation. Davor wird sie nicht beim Namen genannt: „the elements of a nonempty subset of $\mathcal{H}$“, nicht „the elements of $\mathcal{C}$“.
- Ein Lemma oder Satz nennt alle seine Voraussetzungen selbst: `Let $\mathcal{C} \subseteq \mathcal{H}$ be compact and let $\varepsilon \in \mathbb{R}_{>0}$. Then ...`.
- Randfälle werden festgelegt (leere Menge, kein Minimum, unendlich), zum Beispiel `and $L(\varepsilon,\mathcal{C}) \define \infty$ if no such pair exists`.
- Jede Behauptung bekommt ihren Grund im selben oder im nächsten Satz, auch wenn sie klein ist (`The minimum exists, because ...`).

| Falsch | Warum | Richtig |
| --- | --- | --- |
| describe every point of an ellipsoid up to an error ε | ε ist nicht eingeführt, und es ist unklar, worauf sich der Fehler bezieht | Erst die Definition des gleichmäßigen Fehlers, davor nur in Worten: "up to a prescribed error" |
| a subset C ⊆ H, which we call a class | Begriff wird nebenbei getauft und ist unscharf | In der Definition: `Let $\mathcal{C} \subseteq \mathcal{H}$ be nonempty.` |
| An encoder turns an element f into a string of ℓ bits | f und ℓ sind nicht eingeführt | `The following definition introduces binary encoders and decoders and thereby specifies what it means that an element of a nonempty subset of $\mathcal{H}$ is encoded by $\ell \in \mathbb{N}$ bits.` |
| The set of far fields of the unit ball (Corollary 1.10) is an ellipsoid whose semi axes are ... | Ergebnis und Objekte nicht sauber getrennt | `As shown in Corollary 1.10, the set $\mathcal{K}$ of far fields (Definition 1.x) induced by current densities $\mathbf{J} \in \mathcal{B}$ (Definition 1.y) is an ellipsoid ... Furthermore, as shown in Theorem 1.8, its semi axes are ...` |
| The bounds for ellipsoids were first shown in [2] | Welche Schranken? Sie kommen erst später | Den Satz dorthin stellen, wo die Schranken stehen, und sie benennen |

## 3. Nicht vorgreifen, nicht zu weit zurückgreifen

- Kein Ergebnis und kein Begriff wird benutzt, bevor er dasteht.
- **Keinerlei Vorgriffe** (Supervisor-Regel, vom Nutzer am 24.11.2026 bekräftigt): kein Verweis auf etwas, das erst später kommt, auch kein Wegweiser. Also kein „Lemmas 2.11 and 2.12 below“, kein „see Section 2.8.2“, kein „Theorem 2.21 applies this“, keine Bildunterschrift, die ein späteres Lemma nennt, und kein „see Figure 2.1“ vor dem Bild. Ein Bild steht hinter der Stelle, die es illustriert, und wird danach rückwärts erwähnt (`\begin{figure}[H]`, damit es nicht nach vorne rutscht).
- Wenn eine Brücke ohne Vorgriff nicht geht, wird der Satz weggelassen. Lieber eine Information weniger als ein Vorgriff.
- Die Einleitung eines Abschnitts sagt in Worten, was definiert und was bewiesen wird, ohne Symbole und ohne Begriffe, die erst später kommen.
  Das gilt auch dann, wenn ein Verweis auf die spätere Definition dahinter steht: `the covering number (Definition 1.2)` vor Definition 1.2 ist Vorgreifen.
  Stattdessen wird der Inhalt in gewöhnlichen Worten umschrieben (`the number of balls of a given radius that are needed to cover the subset`).
- Auch der Satz direkt vor einer Definition benutzt die Begriffe nicht, die sie erst einführt.
- Liegt ein Objekt weit zurück, wird es mit Verweis neu aufgerufen statt stillschweigend vorausgesetzt (`As shown in Corollary 1.12, ...`, `the ellipsoid $\mathcal{E}$ of Definition 1.3`).
- Ein Satz vor einer Definition sagt genau, was die Definition leistet: Sie führt Begriffe ein und legt damit fest, was etwas bedeutet. Sie „zeigt“ oder „macht“ nichts („makes precise how … are encoded“ ist zu ungenau).
- Kein Themenwechsel ohne Brücke: Wenn ein Satz ein Problem nennt („is therefore difficult to determine directly“), sagt der nächste, wie damit umgegangen wird, ohne nach vorne zu verweisen („For this reason, the minimax code length of $\mathcal{C} \subseteq \mathcal{H}$ is related to the number of closed balls of a given radius that are required to cover $\mathcal{C}$ itself. For the ellipsoids considered in this thesis, this number is easier to determine.“), bevor das neue Objekt eingeführt wird.
- Ein früheres Ergebnis wird mit „As shown in \cref{...}, ...“ eingeleitet.
- Die Einleitung eines Abschnitts kündigt nicht den ganzen Aufbau an. Was ein Unterabschnitt tut, steht am Anfang dieses Unterabschnitts, wo es relevant wird.
- Wörter wie "this", "these bounds", "such a threshold", "the above" müssen sich auf etwas beziehen, das im selben oder im vorigen Satz steht.
  Sonst wird das Objekt beim Namen genannt oder mit `\cref` und `\eqref` referenziert.
- Der Text muss sich trotzdem flüssig lesen lassen.
  Zwischen zwei Definitionen oder Lemmas steht ein kurzer Übergang, der sagt, was als Nächstes kommt und wozu.

## 4. Schlüsselbegriffe mit Verweis auf ihre Definition

Jeder Fachbegriff mit einer Schlüsselrolle hat eine Definition, und wo er fern von dieser Definition benutzt wird, steht dahinter in Klammern, wo sie zu finden ist.

- Beim ersten Auftreten in einem Abschnitt, und wieder am Anfang eines neuen Unterabschnitts oder einer Diskussion: `the minimax code length (\cref{def:CodeLength})`.
- Bei Begriffen aus einem anderen Abschnitt immer: `The set of far fields of the unit ball (\cref{cor:FarFieldEllipsoid}) is an ellipsoid ...`.
- Nicht bei jedem Vorkommen wiederholen.
  Direkt nach der Definition und innerhalb desselben Gedankengangs reicht der Begriff allein.
- Gibt es für einen Schlüsselbegriff noch keine Definition, auf die man verweisen kann, dann fehlt die Definition und muss geschrieben werden.

## 5. Formale Sprache

Keine Umgangssprache, keine Metaphern, keine vermenschlichten Objekte und keine Kommentare über den Text selbst.

| Sloppy | Formal |
| --- | --- |
| This section does not use anything about antennas. | streichen, oder: `Throughout this section, $\mathcal{H}$ denotes a Hilbert space ...` |
| The decoder only sees the bits, so it usually cannot return f itself. | `A decoder maps this string to an element of $\mathcal{H}$.` |
| counting bits is the same as counting balls | `the minimax code length is bounded from below and from above by the metric entropy` |
| every ball can get its own name | `there exists an injective map $b : \{1, \dots, K\} \to \{0,1\}^\ell$` |
| We would like to use these outputs as centers. But ... | `The elements $d_1, \dots, d_m$ lie in $\mathcal{H}$ but not necessarily in $\mathcal{C}$, whereas Definition 1.2 requires ...` |
| dropping these directions costs at most ε/4 | Die Ungleichung hinschreiben und mit `Hence` einleiten |
| A direction with a small semi axis costs nothing. | `Both bounds depend only on the semi axes larger than a constant multiple of $\varepsilon$.` |
| the bits that describe an element | `the bits that encode an element` |
| the upper bound is of order k² as well | Die Schranke ausrechnen: `$\leq 2(k+1)^2$` |
| The supremum in (2.74) is taken over all elements of C, so a single length ℓ suffices for every f ∈ C. | Sagen, was die Formel inhaltlich bedeutet, nicht wie sie gebaut ist: `Then the encoder $E$ maps every element $f \in \mathcal{C}$ to a binary string of length $\ell$, … The length $\ell$ is the same for all elements of $\mathcal{C}$.` Wörter wie „same“, „such“, „this“ brauchen ein ausdrückliches Bezugsobjekt („the same for all elements of $\mathcal{C}$“). |
| it may return anything, for example c₁ | `$D(s) \define c_1$ for every binary string $s$ that is not in the image of $b$` |

Weitere Regeln:

- Präzise Verben: denotes, is defined by, satisfies, exists, holds, follows from, implies, is at most, is bounded by.
- Zu vermeiden: get, look at, go the other way, turn into, matter, for a reason, anyway, usually, basically, just, of course, obviously, "it is easy to see".
- Kein "about", "roughly", "≈" und kein "grows like" ohne eine Ungleichung oder eine `$O$`-Aussage, die das belegt.
- Mengen sind Mengen: `the set $\{c_1, \dots, c_K\}$`, `has $K$ elements`, nicht "the points c_i" ohne Menge.
- Ein Begriff, ein Wort.
  Wer "encoder" und "decoder" definiert hat, schreibt danach nicht "code", "name" oder "output" für dasselbe Objekt.
- Schreibweise: `semi axis` und `semi axes`, ohne Bindestrich.
- "We" sparsam.
  Besser ist das Objekt als Subjekt (`The proof constructs ...`, `This subsection bounds ...`) oder `Let ...`.
- Erklärungen und Beispiele sind erlaubt, wenn sie als solche markiert sind (`For example, ...`) und selbst exakt sind.

## 6. Zitieren

Nie nur die Nummer als Satzteil ("in [2]", "shown in [3]").
Die Autoren werden mit Namen genannt, die Nummer folgt.

| Falsch | Richtig |
| --- | --- |
| The definitions are taken from [1]. | `The following definition is taken from Elbr\"achter et al.\ \cite{Elbrachter2021}.` |
| The bounds for ellipsoids were first shown in [2]. | `Bounds of this type were first proved by Kolmogorov and Tikhomirov \cite{Kolmogorov1959}.` |
| ... is compact [3, Theorem 45.1]. | `By Munkres \cite[Theorem~45.1]{Munkres2000}, ...` |

- Wenn möglich wird die Originalquelle zitiert, also die Arbeit, die den Begriff oder das Resultat eingeführt hat, und nicht nur eine spätere Arbeit, die ihn übernimmt.
  Wird die Formulierung einer späteren Arbeit benutzt, stehen beide da: `It follows Donoho \cite{Donoho1993} and Grohs \cite{Grohs2015} and is stated in the form given by Elbr\"achter et al.\ \cite[Definition~IV.1]{Elbrachter2021}.`
- Ab drei Autoren: Erstautor und „et al.“ (`Elbr\"achter et al.\ \cite{...}`, mit `\ ` nach dem Punkt). Bei zwei Autoren beide Namen (`Kolmogorov and Tikhomirov`).
- Die Stelle wird genau angegeben (`\cite[Theorem~45.1]{...}`), wenn ein bestimmtes Resultat benutzt wird.
- Das Zitat steht an der Stelle, an der das Zitierte vorkommt, und nicht gesammelt in der Einleitung.

## 7. Gleichungen nummerieren

Jede abgesetzte Formel bekommt eine Nummer, auch Definitionen und Zwischenschritte in Beweisen.
Also kein `\notag`, kein `equation*` und kein `\[ ... \]`.
Geht eine Kette in `align` über mehrere Zeilen, bekommt nur die letzte Zeile die Nummer.

## 8. Bilder

Alle Bilder werden mit der Vorlage `tikztool/tikzdrawings.sty` gezeichnet (in `thesis.tex` geladen), Referenz sind die drei Bilder von Abschnitt 1.8 in `figures/`.

- Aufbau wie in den Beispielen der Vorlage: das Bild als `pic` definieren und mit `\tdPrintFig` ausgeben.
- Linien nur mit den Stilen der Vorlage: `td/wide` für Umrisse, `td/narrow` für Hilfs- und Maßlinien, `td/hidden` für gestrichelte Linien, `td/fine` für Gitter. Nur Schwarz und Grau.
- Maße mit `\tdDim`, Pfeile mit `\tdAxis` oder `\tdVector`, Beschriftungen in vollen Bereichen nach außen ziehen mit `\tdLabelLine*`.
- Die Geometrie muss stimmen und wird nachgerechnet: eine Überdeckung überdeckt die Menge wirklich, Punkte liegen in der Menge, in der sie laut Text liegen, Abstände halten die behaupteten Schranken ein. Das Ergebnis der Prüfung steht als Kommentar im Kopf der Bilddatei.
- Keine Beschriftung überlappt eine Linie, einen Punkt oder eine andere Beschriftung. Nach jeder Änderung das Bild im PDF ansehen.
- Im Bild stehen nur Symbole, die im Text definiert sind. Erklärender Text gehört in die Bildunterschrift.

## 9. Checkliste vor der Abgabe eines Abschnitts

1. Stehen alle Titel in Title Case?
2. Den Abschnitt von oben nach unten lesen und bei jedem Symbol und jedem Fachbegriff fragen: Wo wurde das eingeführt? Steht die Stelle davor?
3. Hat jedes Symbol beim ersten Auftreten Quantor und Menge?
4. Bezieht sich jedes "this", "these", "such" und "the bound" auf etwas im selben oder im vorigen Satz?
5. Gibt es Sätze, die man so nur sagen, aber nicht in ein Paper schreiben würde?
6. Steht bei jedem Zitat der Name der Autoren?
7. Nennt jedes Lemma alle seine Voraussetzungen?
8. Liest sich der Text ohne Sprünge, mit einem Übergang zwischen den Blöcken?
9. Hat jede abgesetzte Formel eine Nummer?
10. Steht hinter jedem Schlüsselbegriff, der fern von seiner Definition benutzt wird, der Verweis auf die Definition?
11. Sind die Bilder mit der Vorlage gezeichnet, geometrisch nachgerechnet und frei von Überlappungen?
12. Steht jedes Objekt in einer nummerierten Definition, und wird jede Menge in der Aussage eingeführt, die von ihr abhängt?
13. Sind die Unterabschnitte nummeriert, außer „Notation“?
