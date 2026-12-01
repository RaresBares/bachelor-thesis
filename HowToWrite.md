# How To Write

Schreibregeln für die gesamte Thesis.
Sie fassen das Feedback des Betreuers (22.11.2026 und 24.11.2026) und alle Korrekturen des Autors bis zum 28.11.2026 zusammen.

**Maßstab sind die Seiten 36 und 37**, also der Anfang von Abschnitt 2.8 „Code Length and Metric Entropy of an Ellipsoid“ (`proofs/08_EllipsoidEntropy.tex`, Zeilen 42 bis 160, Export in `pages_36_37.pdf`).
Jeder Abschnitt der Thesis wird so geschrieben wie diese zwei Seiten.
Die Nummern in Teil A (Definition 2.1, Lemma 2.11, Formel (2.75) usw.) sind die des Exports vom 28.11.2026. Im aktuellen Build können sie sich verschoben haben, weil davor neue Definitionen hinzugekommen sind.
Teil A beschreibt sie Satz für Satz, Teil B leitet daraus die allgemeinen Regeln ab, und Teil C legt fest, wann ein Abschnitt fertig ist.

---

# Teil A: Die Referenzseiten 36 und 37, Satz für Satz

## A.1 Abschnittseinleitung (drei Sätze, vor „Notation“)

> As shown in Corollary 2.10, the set $\mathcal{K}$ of far fields (Definition 1.24) induced by current densities $\mathbf{J} \in \mathcal{B}$ (Definition 1.4) is an ellipsoid in the far-field space $\mathcal{H}_\infty$ (Definition 1.6).
> Furthermore, as shown in Theorem 2.8, its semi axes are the singular values of the far-field operator (Definition 1.23).
> This section quantifies the number of bits that are required to encode every element of such a set up to a prescribed error.

Was diese drei Sätze ausmacht:

1. **Erster Satz: Anknüpfung an ein früheres Ergebnis.**
   - Er beginnt mit „As shown in \cref{…}, …“. Das ist die feste Formel, mit der ein früheres Ergebnis aufgerufen wird.
   - Jedes Objekt wird zuerst mit seinem Namen in Worten genannt, dann mit seinem Symbol, dann folgt in Klammern die Definition: „the set $\mathcal{K}$ of far fields (Definition 1.24)“, „current densities $\mathbf{J} \in \mathcal{B}$ (Definition 1.4)“, „the far-field space $\mathcal{H}_\infty$ (Definition 1.6)“.
   - Die Klammer zeigt auf eine **Definition**. Das Ergebnis selbst steht hinter „As shown in“ und wird nicht ein zweites Mal genannt. Hinter „the far-field ellipsoids“ steht also nur „(Corollary 2.10)“ und nicht zusätzlich die Definition.
   - Jedes Symbol steht mit seiner Menge da: „$\mathbf{J} \in \mathcal{B}$“, nicht nur „$\mathbf{J}$“.
   - Es wird gesagt, *wo* etwas liegt: „an ellipsoid **in the far-field space** $\mathcal{H}_\infty$“, nicht „an ellipsoid“.
2. **Zweiter Satz: ein weiteres früheres Ergebnis.** Er beginnt mit „Furthermore, as shown in \cref{…}, …“. „its“ bezieht sich eindeutig auf das Subjekt des vorigen Satzes.
3. **Dritter Satz: das Ziel des Abschnitts in Worten.**
   - Er beginnt mit „This section …“ und einem präzisen Verb (quantifies, determines, bounds, constructs).
   - Er benutzt kein Symbol und keinen Begriff, der erst im Abschnitt definiert wird. Statt „the minimax code length up to the error ε“ steht „the number of bits that are required to encode every element of such a set up to a prescribed error“.
   - „such a set“ hat ein ausdrückliches Bezugsobjekt im vorigen Satz.

Was in der Einleitung **nicht** steht: keine Vorschau auf den Aufbau („First … then …“), keine Namen späterer Lemmas, keine Motivation über Antennen oder Anwendungen und kein Platzhalter.

## A.2 „Notation“ (unnummeriert)

> Throughout this section, $\mathcal{H}$ denotes a Hilbert space with inner product $\langle\cdot,\cdot\rangle$ and induced norm $\|\cdot\|$.
> The set of positive integers is denoted by $\mathbb{N}$, the set of real numbers by $\mathbb{R}$, and the set of positive real numbers by $\mathbb{R}_{>0}$.
> The logarithm to base $2$ is denoted by $\log$.
> For $\ell \in \mathbb{N}$, the set of binary strings of length $\ell$ is denoted by $\{0,1\}^\ell$.

- `\subsection*{Notation}`, die einzige Überschrift ohne Nummer, und es heißt „Notation“, nicht „Conventions“.
- Sie legt nur Bezeichnungen fest, in jedem Satz eine Sorte: zuerst der Raum, dann die Zahlbereiche, dann Funktionen, dann abgeleitete Mengen.
- Die Sätze stehen im Passiv mit „denotes“ und „is denoted by“. Der erste beginnt mit „Throughout this section,“.
- Hängt eine Bezeichnung von einer Größe ab, so wird diese Größe zuerst quantifiziert: „For $\ell \in \mathbb{N}$, the set … is denoted by …“.
- Mengen, von denen eine Definition oder Aussage abhängt (wie $\mathcal{C}$), stehen **nicht** hier, sondern in der Definition oder Aussage selbst (siehe A.4).
- Benutzt ein Abschnitt Objekte aus Kapitel 1, darf die Notation deren Symbole mit Verweis auf die Definition wiederholen: „Throughout this section, $\mathcal{J}$ denotes the space of currents (Definition 1.4) …“.

## A.3 Nummerierter Unterabschnitt und Überleitung zur Definition

> **2.8.1 Bits and Balls**
>
> The following definition introduces binary encoders and decoders and thereby specifies what it means that an element of a nonempty subset of $\mathcal{H}$ is encoded by $\ell \in \mathbb{N}$ bits.
> It follows Donoho [1] and Grohs [2] and is stated in the form given by Elbrächter et al. [3, Definition IV.1].

- Unterabschnitte mit Inhalt sind nummeriert (`\subsection{…}`), und ihr Titel steht in Title Case.
- Der Satz vor einer Definition sagt genau, was sie leistet: „The following definition introduces ⟨Begriffe⟩ and thereby specifies what it means that …“. Eine Definition „zeigt“ nichts und „macht“ nichts „präzise“.
- Dieser Satz benutzt die neuen Begriffe nur als Namen dessen, was eingeführt wird, aber noch nicht ihre Symbole. Eine Menge, die erst in der Definition eingeführt wird, heißt hier „a nonempty subset of $\mathcal{H}$“ und nicht $\mathcal{C}$.
- Neue Größen, die im Satz vorkommen, bekommen ihre Menge: „$\ell \in \mathbb{N}$ bits“.
- Der zweite Satz nennt die Quelle mit Autorennamen. Zitiert wird die Originalarbeit, und wenn die Form einer späteren Arbeit übernommen wird, auch diese mit genauer Stelle: „It follows ⟨Original⟩ \cite{…} and is stated in the form given by ⟨Autor⟩ et al.\ \cite[Definition~IV.1]{…}.“

## A.4 Die Definition selbst (Definition 2.1)

> **Definition 2.1 (Minimax Code Length and Optimal Exponent).** Let $\mathcal{C} \subseteq \mathcal{H}$ be nonempty.
> For $\ell \in \mathbb{N}$, the sets of binary encoders and binary decoders of length $\ell$ are
> $$\mathfrak{E}^\ell := \{E : \mathcal{C} \to \{0,1\}^\ell\} \quad\text{and}\quad \mathfrak{D}^\ell := \{D : \{0,1\}^\ell \to \mathcal{H}\}. \tag{2.73}$$
> For $\varepsilon \in \mathbb{R}_{>0}$, a pair $(E,D) \in \mathfrak{E}^\ell \times \mathfrak{D}^\ell$ achieves uniform error $\varepsilon$ over $\mathcal{C}$ if
> $$\sup_{f\in\mathcal{C}} \|D(E(f)) - f\| \leq \varepsilon. \tag{2.74}$$
> For $\varepsilon \in \mathbb{R}_{>0}$, the minimax code length of $\mathcal{C}$ is the smallest length $\ell \in \mathbb{N}$ for which such a pair exists,
> $$L(\varepsilon,\mathcal{C}) := \min\{\ell \in \mathbb{N} : \exists\,(E,D) \in \mathfrak{E}^\ell \times \mathfrak{D}^\ell \text{ that achieves uniform error } \varepsilon \text{ over } \mathcal{C}\}, \tag{2.75}$$
> and $L(\varepsilon,\mathcal{C}) := \infty$ if no such pair exists for any $\ell \in \mathbb{N}$.
> The optimal exponent of $\mathcal{C}$ is
> $$\gamma^*(\mathcal{C}) := \sup\{\gamma \in \mathbb{R}_{>0} : L(\varepsilon,\mathcal{C}) \in O(\varepsilon^{-1/\gamma}),\ \varepsilon \to 0\}. \tag{2.76}$$

Aufbau:

1. **Name in Title Case** in der optionalen Klammer, `\label{def:…}`.
2. **Erster Satz: die Objekte, von denen die Definition abhängt**, mit ihren Eigenschaften: „Let $\mathcal{C} \subseteq \mathcal{H}$ be nonempty.“ Hier wird $\mathcal{C}$ zum ersten Mal beim Namen genannt.
3. **Jeder weitere Satz definiert genau einen Begriff**, und zwar immer in derselben Reihenfolge:
   - zuerst der Quantor mit der Menge der freien Größe: „For $\ell \in \mathbb{N}$,“ oder „For $\varepsilon \in \mathbb{R}_{>0}$,“,
   - dann der Begriff **in Worten**, so formuliert, dass er schon ohne die Formel verständlich ist: „the minimax code length of $\mathcal{C}$ is the smallest length $\ell \in \mathbb{N}$ for which such a pair exists,“,
   - dann ohne Doppelpunkt, nur mit Komma oder „are“, „is“, „if“, die abgesetzte und nummerierte Formel mit `\define`,
   - Formeln enden mit einem Satzzeichen (Punkt oder Komma).
4. **Randfälle** stehen direkt hinter der Formel im selben Satz: „and $L(\varepsilon,\mathcal{C}) := \infty$ if no such pair exists for any $\ell \in \mathbb{N}$.“
5. **Im Fließtext** stehen nur Symbole und Zugehörigkeiten wie $(E,D) \in \mathfrak{E}^\ell \times \mathfrak{D}^\ell$. Ungleichungen, Brüche, Summen und Suprema stehen abgesetzt.
6. Bedingungen in einer Formel dürfen in Worten stehen, wenn das lesbarer ist: „$\exists\,(E,D) \in \ldots$ that achieves uniform error $\varepsilon$ over $\mathcal{C}$“, und in Definition 2.2 „for every $f \in \mathcal{C}$ there exists an $i \in \{1,\dots,K\}$ with $\|f - c_i\| \le \varepsilon$“.

## A.5 Nach der Definition: was sie bedeutet

> The length $\ell$ in (2.75) is the same for all elements of $\mathcal{C}$, so $L(\varepsilon,\mathcal{C})$ is the smallest number of bits with which every element of $\mathcal{C}$ can be encoded up to the error $\varepsilon$.
> A larger optimal exponent corresponds to a slower growth of $L(\varepsilon,\mathcal{C})$ as $\varepsilon \to 0$.

- Die Erklärung sagt, was die Formel **inhaltlich bedeutet**, und nicht, wie sie gebaut ist. Also nicht „The supremum in (2.74) is taken over all elements of …“.
- „same“, „such“ und „this“ haben ein ausdrückliches Bezugsobjekt: „the same **for all elements of $\mathcal{C}$**“.
- Je ein Satz pro eingeführtem Begriff, in der Reihenfolge der Definition.

## A.6 Brücke zum nächsten Begriff

> The minimum in (2.75) ranges over all encoders and decoders and is therefore difficult to determine directly.
> For this reason, the minimax code length of $\mathcal{C} \subseteq \mathcal{H}$ is related to the number of closed balls of a given radius that are required to cover $\mathcal{C}$ itself.
> For the far-field ellipsoids considered in this thesis (Corollary 2.10), this number is easier to determine.
> The following definition introduces $\varepsilon$-coverings.

Vier Schritte, die bei jedem Themenwechsel wiederkehren:

1. **Problem:** Was am bisherigen Begriff schwierig ist, mit Grund („ranges over all encoders and decoders and is therefore …“).
2. **Ausweg:** „For this reason, …“ und das neue Objekt **in gewöhnlichen Worten**, ohne seinen Fachbegriff, der noch nicht definiert ist („the number of closed balls of a given radius that are required to cover $\mathcal{C}$ itself“ statt „the covering number“).
3. **Warum es hilft:** mit einem Rückverweis auf ein **früheres** Ergebnis („For the far-field ellipsoids considered in this thesis (Corollary 2.10), …“), nie mit einem Vorgriff wie „as Lemma 2.11 below shows“.
4. **Ankündigung:** „The following definition introduces …“.

## A.7 Definition 2.2 und was danach kommt

> **Definition 2.2 (Covering Number and Metric Entropy).** Let $\mathcal{C} \subseteq \mathcal{H}$ be nonempty and let $\varepsilon \in \mathbb{R}_{>0}$.
> For $K \in \mathbb{N}$, a set $\{c_1,\dots,c_K\} \subseteq \mathcal{C}$ is an $\varepsilon$-covering of $\mathcal{C}$ if (2.77) ….
> The covering number of $\mathcal{C}$ is the smallest number of elements of an $\varepsilon$-covering of $\mathcal{C}$, (2.78) and $N(\varepsilon;\mathcal{C}) := \infty$ if no $\varepsilon$-covering of $\mathcal{C}$ exists.
> The metric entropy of $\mathcal{C}$ is the logarithm of the covering number, (2.79).
>
> For every nonempty compact set $\mathcal{C} \subseteq \mathcal{H}$ and every $\varepsilon \in \mathbb{R}_{>0}$, the covering number $N(\varepsilon;\mathcal{C})$ is finite by the definition of compactness.
> The following two lemmas bound the minimax code length (Definition 2.1) by the metric entropy (Definition 2.2).

- Dasselbe Schema wie bei Definition 2.1: Objekte im ersten Satz, ein Begriff pro Satz, der Begriff in Worten vor der Formel, Randfall hinten angehängt.
- Danach eine **Wohldefiniertheitsaussage mit Grund in einem kurzen Satz**: „… is finite by the definition of compactness.“ Allgemein bekannte Argumente werden nicht ausgerollt.
- Die **Ankündigung des nächsten Blocks** nennt, was die Lemmas tun, und setzt hinter jeden Schlüsselbegriff den Verweis auf seine Definition („the minimax code length (Definition 2.1)“). Sie nennt keine Lemma-Nummern.

## A.8 Lemma und Beweis (Lemma 2.11)

> **Lemma 2.11 (Upper Bound on the Code Length).** Let $\mathcal{C} \subseteq \mathcal{H}$ be nonempty and compact, and let $\varepsilon \in \mathbb{R}_{>0}$. Then (2.80).
>
> *Proof.* The proof constructs an encoder and a decoder from an $\varepsilon$-covering of $\mathcal{C}$.
> Let (2.81) $K := N(\varepsilon;\mathcal{C})$, $\ell := \max\{1, \lceil\log K\rceil\}$, and let $\{c_1,\dots,c_K\}$ be an $\varepsilon$-covering of $\mathcal{C}$ with $K$ elements.
> Since the number $2^\ell$ of binary strings of length $\ell$ is at least $K$, there exists an injective map (2.82).
> For $f \in \mathcal{C}$, the index (2.83) exists by (2.77).

- Die Aussage führt alle ihre Objekte und Voraussetzungen selbst ein: „Let … be nonempty and compact, and let $\varepsilon \in \mathbb{R}_{>0}$. Then“, und danach kommt die abgesetzte Formel.
- Der **erste Satz des Beweises** sagt in Worten, was der Beweis tut („The proof constructs … from …“, „The proof compares volumes in …“).
- Hilfsgrößen werden mit „Let“ und einer nummerierten Formel eingeführt.
- **Jede Behauptung hat ihren Grund** im selben Satz („Since …, there exists …“, „… exists by (2.77)“), und Gleichungen aus früheren Stellen werden mit `\eqref` genannt, bei Ketten über dem Relationszeichen (`\overset{\eqref{…}}{\leq}`).
- **Jede abgesetzte Formel hat eine Nummer**, auch in Beweisen.
- Längere Beweise werden durch `\proofstep{Name in Title Case.}` gegliedert (zum Beispiel „Projection.“, „Covering in $\mathbb{R}^N$.“, „Volume Comparison.“), nicht durch „Step 1“.

## A.9 Was auf den Seiten nicht vorkommt

- Kein „we“, kein „our“, kein „let us“.
- Keine Vorgriffe: kein „below“, kein „see Lemma 2.12“, kein „in Section 2.8.2“, kein „see Figure 2.1“ vor dem Bild.
- Kein Begriff, der vor seiner Definition benutzt wird.
- Keine Umgangssprache, keine Metaphern, keine vermenschlichten Objekte.
- Keine nackten Zahlen als Satzteil bei Zitaten („in [3]“).
- Kein Platzhalter (`\misspar`).
- Ein Satz pro Quelltextzeile, kurze Aussagesätze im Präsens.

---

# Teil B: Allgemeine Regeln

## B.1 Aufbau jedes Abschnitts

```latex
As shown in \cref{<früheres Ergebnis>}, <Objekt in Worten> $<Symbol>$ (\cref{<Definition>}) <Eigenschaft>.
Furthermore, as shown in \cref{<früheres Ergebnis>}, <weitere Eigenschaft>.
This section <Verb> <Ziel in Worten, ohne neue Begriffe>.

\subsection*{Notation}

Throughout this section, $<Symbol>$ denotes <Objekt> (\cref{<Definition>}).
The set of ... is denoted by $<Symbol>$.

\subsection{<Erster Unterabschnitt in Title Case>}

The following definition introduces <Begriffe> and thereby specifies <was damit festgelegt ist>.
It follows <Autor> \cite{...} and is stated in the form given by <Autor> et al.\ \cite[<Stelle>]{...}.

\begin{definition}[<Name in Title Case>]
\label{def:<Name>}
Let <Objekt> be <Eigenschaft>.
For $<Größe> \in <Menge>$, the <Begriff> of <Objekt> is <Begriff in Worten>,
\begin{equation}
  <Symbol> \define <Formel>.
  \label{eq:<Name>}
\end{equation}
\end{definition}

<Was die Definition inhaltlich bedeutet.>
<Problem. For this reason, ... . Warum es hilft, mit Rückverweis.>
The following lemma <was es tut> (\cref{<Definition>}).

\begin{lemma}[<Name in Title Case>]
\label[lemma]{lem:<Name>}
Let ... . Then
\begin{equation} ... \end{equation}
\end{lemma}
\begin{proof}
The proof <Verb> ... .
...
\end{proof}

\subsection{Discussion}

<Ein Satz: was die folgenden Bemerkungen zusammenfassen.>

\begin{remark}[<Titel in Title Case, zum Beispiel Interpretation>]
\label[remark]{rem:<Name>}
Let <Objekte der Hauptaussage, mit Verweis auf ihre Definitionen>.
As shown in \cref{<Ergebnisse dieses Abschnitts>}, <zusammengefasste Aussage als nummerierte Formel>.
<Was das Ergebnis inhaltlich bedeutet, in zwei bis vier Sätzen, ohne Vorgriff.>
\end{remark}
```

- Die **Einleitung** besteht aus einem bis drei Sätzen wie in A.1. Im ersten Abschnitt eines Kapitels, vor dem es noch kein Ergebnis gibt, knüpft der erste Satz an die Definitionen aus Kapitel 1 an: „The far-field operator $F$ (Definition 1.23) maps …“.
- Ein Abschnitt mit Ergebnissen endet mit `\subsection{Discussion}`: ein einleitender Satz und eine oder mehrere Bemerkungen (`remark`, siehe D.3), die die Objekte neu einführen („Let …“), die Hauptergebnisse mit „As shown in …“ in einer Formel zusammenfassen und sagen, was sie bedeuten. Ein Verweis auf spätere Abschnitte („This is used in Section 3.2“) ist auch hier verboten.
- Was ein Unterabschnitt tut, steht in seinem ersten Satz („This subsection bounds …“), nicht in der Einleitung des Abschnitts.
- Ein Unterabschnitt, der an einen früheren anknüpft, beginnt wie 2.8.2: „As shown in Corollary 2.13, the minimax code length (Definition 2.1) of a nonempty compact set is bounded … This subsection bounds …“.

## B.2 Titel in Title Case

Alle Titel stehen in Title Case: Kapitel, Abschnitte, Unterabschnitte, die Namen von Definitionen, Lemmas, Sätzen und Korollaren, die `\proofstep`-Überschriften, das Feld `Title:` im Dateikopf und die Kästen im Roadmap-Bild.

- Groß geschrieben werden das erste und das letzte Wort sowie Substantive, Verben, Adjektive, Adverbien und Pronomen.
- Klein bleiben Artikel (a, an, the), kurze Präpositionen (of, in, on, for, to, by, at, from, with) und Konjunktionen (and, or, but, nor).
- Bei Bindestrichwörtern werden beide Teile groß geschrieben (Far-Field, Near-Field).
- Bildunterschriften sind Sätze und stehen in normaler Schreibweise.

| Falsch | Richtig |
| --- | --- |
| Bits and balls | Bits and Balls |
| Bounds for the far-field singular values | Bounds for the Far-Field Singular Values |
| `\begin{lemma}[Upper bound on the code length]` | `\begin{lemma}[Upper Bound on the Code Length]` |

## B.3 Lesen wie ein Computer: erst definieren, dann benutzen

Der Text wird von oben nach unten gelesen, und an jeder Stelle darf nur vorkommen, was vorher eingeführt wurde.

- **Jedes Symbol** wird beim ersten Auftreten mit Quantor und Menge eingeführt: `For $\ell \in \mathbb{N}$`, `Let $\varepsilon \in \reals_{>0}$`. `Let $\varepsilon > 0$` reicht nicht. Bei zweiseitigen Schranken heißt es `Let $\varepsilon \in \reals$ with $0 < \varepsilon < \sigma_1$`.
- **Wie in einem Mathe-Skript:** Jedes Objekt, mit dem die Thesis arbeitet (Räume, die Menge der Ströme $\mathcal{B}$, die Menge der Fernfelder $\mathcal{K}$, Operatoren, Dictionaries, Klassen), steht in einer nummerierten `definition`-Umgebung, deren Zutaten vorher definiert sind. Der Fließtext motiviert und verbindet nur. Ein Begriff wird nie nebenbei in einem Nebensatz getauft („which we call a class“).
- **Eine Menge, von der eine Definition oder Aussage abhängt,** wird in dieser eingeführt („Let $\mathcal{C} \subseteq \mathcal{H}$ be nonempty.“). Davor wird sie nicht beim Namen genannt.
- **Lemmas, Sätze und Korollare** nennen alle ihre Objekte und Voraussetzungen selbst, statt sich auf eine Festlegung weiter oben zu verlassen.
- **Randfälle** werden festgelegt (leere Menge, kein Minimum, unendlich).
- **Jede Behauptung** bekommt ihren Grund im selben oder im nächsten Satz.

## B.4 Keine Vorgriffe, Rückgriffe mit „As shown in“

**Keinerlei Vorgriffe** (Betreuer, vom Autor am 24.11.2026 bekräftigt: „Merk dir meine Worte“):

- kein „Lemma 2.11 below“, kein „see Section 2.8.2“, kein „Theorem 2.21 applies this“, kein „will be used later“,
- keine Bildunterschrift, die ein späteres Lemma nennt,
- kein „see Figure 2.1“ vor dem Bild. Ein Bild steht mit `\begin{figure}[H]` **hinter** dem, was es illustriert, und wird danach rückwärts erwähnt: „Figure 2.1 illustrates the constructions in the proofs of Lemmas 2.11 and 2.12.“
- kein Begriff vor seiner Definition, auch nicht mit Verweis dahinter („the covering number (Definition 2.2)“ vor Definition 2.2 ist ein Vorgriff),
- **wenn eine Brücke ohne Vorgriff nicht geht, wird die Information weggelassen.**

Die einzige Ausnahme ist der feste Satz unter einer Aussage, deren Beweis im Anhang steht: `\noindent The proof is in \cref{app:proof_of_…}.` Bei allgemein bekannten Aussagen lautet er `\noindent This is a generally known result. The proof is given in \cref{app:proof_of_…} for completeness.` Er gehört wie ein Zitat zur Aussage, und sonst stünde sie ohne Beweis da. Dasselbe gilt für die Angaben „(proof in Appendix A.x)“ in den Übersichten am Kapitelende.

Rückgriffe:

- Ein früheres Ergebnis wird mit „As shown in \cref{…}, …“ eingeleitet, ein zweites mit „Furthermore, as shown in \cref{…}, …“.
- Liegt ein Objekt weit zurück, wird es mit Verweis neu aufgerufen statt stillschweigend vorausgesetzt („the ellipsoid $\mathcal{E}$ of Definition 2.3“).
- Aus Kapitel 1 darf auf **Definitionen** verwiesen werden, nie auf Abschnitte (siehe D.5). Neue Verweise auf **Fakten** aus Kapitel 1 (Lemmas, Sätze, Ergebnisformeln) werden nicht hinzugefügt: Der Fakt wird dort ausgeschrieben, wo er benutzt wird, mit externem Zitat (zum Beispiel DLMF), wenn es eines gibt. Solche Verweise, die schon bestanden, dürfen bleiben.

## B.5 Fließender Text und Bezüge

- **Kein Themenwechsel ohne Brücke** (siehe A.6): Problem, „For this reason, …“, warum es hilft (rückwärts), Ankündigung.
- Zwischen zwei Definitionen oder Lemmas steht ein kurzer Übergang, der sagt, was als Nächstes kommt und wozu.
- „this“, „these“, „such“, „same“, „the above“, „the bound“ beziehen sich auf etwas im selben oder im vorigen Satz, und dieser Bezug ist eindeutig. Sonst wird das Objekt beim Namen genannt oder mit `\cref` oder `\eqref` referenziert.
- Erklärungen sagen, was eine Formel **bedeutet**, und nicht, wie sie gebaut ist.
- Ein Satz vor einer Definition sagt, welche Begriffe sie einführt und was damit festgelegt wird.

## B.6 Schlüsselbegriffe mit Verweis auf ihre Definition

- Wo ein Schlüsselbegriff fern von seiner Definition benutzt wird, steht dahinter in Klammern die Definition: `the minimax code length (\cref{def:CodeLength})`.
- Das geschieht beim ersten Auftreten in einem Abschnitt und wieder am Anfang eines Unterabschnitts oder einer Diskussion, aber nicht bei jedem Vorkommen.
- Hinter einem Begriff, der über ein Ergebnis eingeführt ist, steht das Ergebnis und nicht zusätzlich die Definition: „the far-field ellipsoids considered in this thesis (Corollary 2.10)“.
- Gibt es für einen Schlüsselbegriff keine Definition, auf die man verweisen kann, fehlt sie und muss geschrieben werden.

## B.7 Formale Sprache

Keine Umgangssprache, keine Metaphern, keine vermenschlichten Objekte und keine Kommentare über den Text.

| Sloppy | Formal |
| --- | --- |
| This section does not use anything about antennas. | streichen |
| The decoder only sees the bits, so it usually cannot return f itself. | `A decoder maps a binary string to an element of $\mathcal{H}$.` |
| counting bits is the same as counting balls | `the minimax code length is bounded from below and from above by the metric entropy` |
| every ball can get its own name | `there exists an injective map $b : \{1,\dots,K\} \to \{0,1\}^\ell$` |
| dropping these directions costs at most ε/4 | Die Ungleichung hinschreiben und mit „Hence“ einleiten |
| the bits that describe an element | `the bits that encode an element` |
| the upper bound is of order k² as well | Die Schranke ausrechnen: `$\leq 2(k+1)^2$` |
| The supremum in (2.74) is taken over all elements of C | `The length $\ell$ in (2.75) is the same for all elements of $\mathcal{C}$, so …` |
| it may return anything, for example c₁ | `$D(s) \define c_1$ for every binary string $s$ that is not in the image of $b$` |
| the following definition makes precise how … are encoded | `The following definition introduces binary encoders and decoders and thereby specifies what it means that …` |

- Präzise Verben: denotes, is defined by, satisfies, exists, holds, follows from, implies, is at most, is bounded by, quantifies, determines, constructs.
- Zu vermeiden: get, look at, turn into, matter, anyway, usually, basically, just, of course, obviously, clearly, „it is easy to see“, „note that“, „recall that“.
- Kein „about“, „roughly“, „≈“ und kein „grows like“ ohne eine Ungleichung oder eine $O$-Aussage, die das belegt.
- Ein Begriff, ein Wort. Wer „encoder“ definiert hat, schreibt nicht „code“ oder „name“ für dasselbe Objekt. „encode“, nicht „describe“.
- Schreibweise: „semi axis“ und „semi axes“, ohne Bindestrich.
- Kein „we“. Subjekt ist das Objekt („The proof constructs …“, „This subsection bounds …“), oder der Satz beginnt mit „Let …“.
- Beispiele sind erlaubt, wenn sie als solche markiert sind („For example, …“) und selbst exakt sind.

## B.8 Mathematik im Text

- Im Fließtext stehen nur Symbole und Zugehörigkeiten ($\ell \in \mathbb{N}$, $(E,D) \in \mathfrak{E}^\ell \times \mathfrak{D}^\ell$, $f \in \mathcal{C}$). Brüche, Summen, Integrale, Ungleichungsketten und Definitionen mit `\define` stehen abgesetzt.
- **Jede abgesetzte Formel hat eine Nummer**: kein `\notag` außer auf den Zwischenzeilen einer mehrzeiligen Kette (dann trägt nur die letzte Zeile die Nummer), kein `equation*` und kein `\[ … \]`.
- Abgesetzte Formeln enden mit einem Satzzeichen.
- Rechnungen sind eine Kette, die mit der definierenden Formel beginnt. Wird ein Schritt durch eine frühere Gleichung begründet, steht deren Nummer über dem Relationszeichen (`\overset{\eqref{…}}{\leq}`).
- Aussagen, die für TE und TM gleich lauten, stehen einmal mit dem Index $s \in \{\mathrm{TE}, \mathrm{TM}\}$.
- Aufzählungen in Aussagen und Beweisschritten beginnen jeweils am Zeilenanfang, auch der erste Punkt.
- Kein „Step 1, 2, …“: Beweise werden mit `\proofstep{Name.}` oder mit „Case 1“ und „Case 2“ gegliedert.

## B.9 Zitieren

- Nie nur die Nummer als Satzteil („in [2]“). Die Autoren werden mit Namen genannt, die Nummer folgt: `By Munkres \cite[Theorem~45.1]{Munkres2000}, …`.
- Bei einem oder zwei Autoren stehen alle Namen da (`Kolmogorov and Tikhomirov`), ab drei Autoren der Erstautor mit „et al.“ (`Elbr\"achter et al.\ \cite{…}`).
- Wenn möglich wird die Originalarbeit zitiert. Wird die Formulierung einer späteren Arbeit benutzt, stehen beide da.
- Die Stelle wird genau angegeben (`\cite[Theorem~45.1]{…}`, bei DLMF die Formelnummer: `\cite[(10.51.2)]{DLMF}`).
- Das Zitat steht dort, wo das Zitierte vorkommt, nicht gesammelt in der Einleitung.
- Es wird nur zitiert, was sicher in der Quelle steht. Ist die genaue Stelle unbekannt, wird die Quelle ohne Stelle zitiert.

## B.10 Bilder

- Alle Bilder werden mit der Vorlage `tikztool/tikzdrawings.sty` gezeichnet (Referenz: die drei Bilder von Abschnitt 2.8 in `figures/`).
- Linien nur mit den Stilen der Vorlage (`td/wide`, `td/narrow`, `td/hidden`, `td/fine`), und nur in Schwarz und Grau.
- Die Geometrie wird nachgerechnet, und das Ergebnis steht als Kommentar im Kopf der Bilddatei. Keine Beschriftung überlappt etwas.
- Im Bild stehen nur Symbole, die im Text vorher definiert sind.
- Platzierung `[H]` hinter dem Illustrierten, mit Rückverweis im Text. Die Bildunterschrift nennt keine späteren Ergebnisse.

---

# Teil C: Wann ein Abschnitt fertig ist

- Im Abschnitt steht **kein `\misspar`** mehr.
  - „Motivation: why do we need this result?“ wird durch die Einleitung nach A.1 ersetzt.
  - „Interpretation: what does the result mean?“ wird durch `\subsection{Discussion}` nach B.1 ersetzt.
  - Zitat-Platzhalter werden durch echte Zitate mit Eintrag in `references.bib` ersetzt.
  - Eine offene mathematische Frage, die sich nicht ohne neue Mathematik schließen lässt, wird nicht durch eine Behauptung ersetzt. Sie bleibt im Kopf der Datei unter „Open questions“ stehen und wird gemeldet.
- Die Mathematik (Formeln, Konstanten, Voraussetzungen, Labels) bleibt erhalten. Umgeschrieben wird die Sprache, ergänzt werden Text, Begründungen und Zitate.
- Der Dateikopf hat `Final: yes`, wenn der Abschnitt keinen Platzhalter mehr enthält. Dann druckt der Build keinen Info-Kasten mehr.
- „Löschen“ heißt: als neue Datei im Ordner `throwaway/` ablegen, nie wirklich entfernen. Der Ordner wird nicht kompiliert und nicht mehr bearbeitet; nichts im Hauptdokument darf auf ihn verweisen.

## C.1 Checkliste vor der Abgabe eines Abschnitts

1. Besteht die Einleitung aus höchstens drei Sätzen nach A.1, mit „As shown in“ und Definitionsverweisen und ohne neue Begriffe?
2. Gibt es den unnummerierten Unterabschnitt „Notation“, der nur Bezeichnungen festlegt?
3. Sind alle Unterabschnitte mit Inhalt nummeriert und alle Titel in Title Case?
4. Steht vor jeder Definition „The following definition introduces … and thereby specifies …“ mit Quelle?
5. Hat jede Definition den Aufbau aus A.4 (Objekte, dann ein Begriff pro Satz, Begriff in Worten vor der Formel, Randfall)?
6. Steht nach jeder Definition, was sie inhaltlich bedeutet?
7. Hat jeder Themenwechsel eine Brücke nach A.6?
8. Den Abschnitt von oben nach unten lesen: Ist jedes Symbol und jeder Begriff vor seiner Benutzung eingeführt, mit Quantor und Menge?
9. Gibt es keinen einzigen Vorgriff (außer dem Satz „The proof is in Appendix …“)?
10. Bezieht sich jedes „this“, „such“, „same“ auf etwas im selben oder im vorigen Satz?
11. Nennt jedes Lemma alle seine Voraussetzungen, und beginnt jeder Beweis mit einem Satz, der sagt, was er tut?
12. Hat jede abgesetzte Formel eine Nummer, und steht im Fließtext keine Ungleichung, kein Bruch und keine Summe?
13. Steht hinter jedem Schlüsselbegriff, der fern von seiner Definition benutzt wird, der Verweis auf die Definition?
14. Steht bei jedem Zitat der Name der Autoren, ab drei Autoren mit „et al.“?
15. Enthält der Abschnitt kein `\misspar` mehr, und hat der Dateikopf `Final: yes`?
16. Endet ein Abschnitt mit Ergebnissen mit einer Diskussion nach B.1?

---

# Teil D: Das Raster

Vorgabe des Autors (28.11.2026): Der mathematische Stil soll durchgehend „eingerastert“ sein. Der Text besteht aus nummerierten Bausteinen wie „Definition 2.5“, „Lemma 2.11“, „Corollary 2.13“, mit dem Beweis direkt darunter. Möglichst wenig fällt aus diesem Raster heraus, und dazwischen stehen kurze Überleitungen und Erklärungen.

## D.1 Die Bausteine

Jeder Inhalt steht in einer nummerierten Umgebung mit einem Namen in Title Case in der optionalen Klammer und mit einem Label:

| Umgebung | Inhalt | Label |
| --- | --- | --- |
| `definition` | jedes Objekt, jede Menge, jeder Raum, jeder Operator, jede Konvention, auf die später verwiesen wird | `\label{def:…}` |
| `lemma`, `proposition`, `theorem`, `corrolary` | jede Aussage, die eine Begründung braucht, mit `proof` direkt darunter oder dem Satz „The proof is in Appendix …“ | `\label[lemma]{lem:…}` usw. |
| `remark` | eine kurze Beobachtung mit Begründung in höchstens drei Sätzen, eine Interpretation, die Diskussion | `\label[remark]{rem:…}` |
| `example` | ein konkreter Fall, der eine Definition oder Aussage veranschaulicht (zum Beispiel ℓ = 1 oder eine Ellipse mit zwei Halbachsen) | `\label[example]{ex:…}` |
| `figure` | ein erklärendes Bild (Teil E) | `\label{fig:…}` |

Bemerkungen und Beispiele haben dieselbe fette Kopfzeile wie Definitionen („Remark 2.17 (Interpretation).“).

## D.2 Was zwischen den Bausteinen steht

Zwischen zwei Bausteinen steht nur:

1. die Abschnittseinleitung (A.1) und die Notation (A.2),
2. der erste Satz eines Unterabschnitts („This subsection …“),
3. die Überleitung vor einem Baustein (A.3, A.6), höchstens vier Sätze: Problem, „For this reason, …“, Ankündigung („The following lemma …“),
4. die Erklärung nach einem Baustein (A.5), höchstens drei Sätze: was er inhaltlich bedeutet, ohne neue Behauptung, die eine Begründung braucht,
5. der Rückverweis auf ein Bild („Figure 2.3 illustrates …“).

Nicht zwischen den Bausteinen stehen Herleitungen, Sätze mit „Indeed, …“, Begründungen von Behauptungen, abgesetzte Formeln mit neuen Aussagen und neue Begriffe.
Eine Behauptung mit Begründung im Fließtext wird zu einem Lemma mit Beweis, oder zu einer Bemerkung, wenn die Begründung höchstens drei Sätze lang ist.
Abgesetzte Formeln stehen nur in Bausteinen und Beweisen.

Beispiel (aus Abschnitt 2.1, vorher):

> The far-field operator is linear, because … It is also bounded. Indeed, let J ∈ 𝒥 … (Formel) … Hence … (Formel). By Kreyszig, every bounded linear operator between Hilbert spaces has a unique adjoint.

Nachher: eine Überleitung („The adjoint of the far-field operator exists if the far-field operator is bounded. The following lemma bounds …“), dann `\begin{lemma}[Boundedness of the Far-Field Operator]` mit der Schranke als Formel, dann `\begin{proof}` mit der Rechnung.

## D.3 Diskussion

Der Unterabschnitt „Discussion“ besteht aus einem einleitenden Satz und einer oder mehreren Bemerkungen mit Titel, zum Beispiel „Remark 2.17 (Interpretation)“ oder „Remark 2.18 (Comparison with the Near Fields)“, wobei der Vergleich nur mit Früherem erlaubt ist.
Eine zusammenfassende Formel, die frühere Ergebnisse kombiniert, steht in der Bemerkung und beginnt mit „As shown in …“.

## D.4 Beweise

- Jede Aussage hat ihren Beweis direkt darunter, oder darunter steht „The proof is in Appendix …“.
- Der erste Satz eines Beweises sagt, was der Beweis tut.
- Beweise mit mehr als etwa zehn Zeilen werden mit `\proofstep{Name in Title Case.}` gegliedert.
- Rechnungen sind Ketten mit `\overset{\eqref{…}}{=}` über dem Relationszeichen.

## D.5 Rückverweise nur auf Bausteine

Vorgabe des Autors: „Wenn man nach hinten referenziert, dann soll das immer als Definition dastehen.“

- Ein Rückverweis zeigt immer auf einen nummerierten Baustein. Bei einem Objekt ist das seine Definition („the far-field operator (Definition 1.27)“), bei einem Ergebnis seine Aussage („As shown in Corollary 2.10, …“).
- Er zeigt nie auf einen Abschnitt („Section 1.1“, „Section 1.2“) und nie auf Fließtext.
- Steht etwas, worauf verwiesen wird, bisher nur im Fließtext, wird es zu einer Definition, einer Bemerkung oder einem Lemma gemacht.
- Formelnummern (`\eqref`) stehen in Beweisen und Rechnungen und dort, wo genau eine bestimmte Formel gemeint ist. Sonst wird der Baustein genannt, in dem die Formel steht („by Definition 1.27“ statt „by (1.103)“).
- Allgemeine Bezeichnungen aus Abschnitt 1.1 (ℕ, ℝ, ℂ, i, Transposition, Konjugation, Konvention des Skalarprodukts, Kronecker-Delta, L²) sind Notation. Sie werden in der Notation eines Abschnitts ohne Verweis wiederholt.
- Für die Begriffe aus Abschnitt 1.1, die Definitionen sind, wird auf diese verwiesen:
  - adjungierter Operator `def:adjoint`,
  - Doppelfakultät `def:double_factorial`,
  - asymptotische Notation ∼ und O `def:asymptotic_notation`,
  - zeitharmonische Felder und Zeitabhängigkeit `def:time_harmonic`,
  - Maxwell-Gleichungen `def:maxwell`.
- „Let k, Z, a ∈ ℝ>0 be as in Section 1.2“ wird zu „Let a ∈ ℝ>0 be the radius of Definition 1.5, and let k, Z ∈ ℝ>0 be the wavenumber and the wave impedance of Definition 1.7“, mit `\cref{def:geometry}` und `\cref{def:wavenumber}`.
- Ausnahmen sind nur der Satz „The proof is in Appendix …“ und die Roadmap, die die Kapitel beschreibt.

---

# Teil E: Erklärende Grafiken

Vorgabe des Autors (28.11.2026): „Versuch überall, wo es kompliziert wird, erklärende Grafiken darzustellen. Nutz die Toolbox, die ich dir gegeben habe. Schau dir die Grafiken nochmal an, ob das so passt.“

## E.1 Wo ein Bild hingehört

Ein Bild steht überall dort, wo ein Sachverhalt räumlich oder als Verlauf leichter zu verstehen ist als in Formeln:

- **Geometrie im Raum:** Kugeln, Sphären, Richtungen, Tangentialvektoren, ebene und Kugelwellen, die Lage von Quellen und Messsphäre.
- **Konstruktionen in Beweisen:** Überdeckungen, Gitter, Projektionen, Abschneiden einer Reihe.
- **Verläufe:** der Abfall der Singulärwerte, Bessel- und Hankelfunktionen, Schranken und ihr Vergleich, als Plot.
- **Diskrete Strukturen:** Abtastpunkte auf der Sphäre, äquidistante Punkte auf dem Kreis, Indexmengen (ℓ, m), Nummerierungen.
- **Mengenoperationen:** Vereinigung und Summe zweier Mengen, Ellipsoide und ihre Halbachsen.

Ein Bild ist eine Erklärung und keine Dekoration. Jeder Abschnitt, in dem etwas davon vorkommt, bekommt mindestens ein Bild.

## E.2 Technik

- Alle Bilder werden mit der Toolbox `tikztool/tikzdrawings.sty` gezeichnet, Plots mit `pgfplots` (in `thesis.tex` geladen) und den Linienstilen der Toolbox.
- **Vorlagen im Repository:**
  - `figures/thin_ellipse_cover.tex` (Geometrie),
  - `figures/covering_number_growth.tex` (Plot),
  - `figures/setting.tex` (Kugeln und Antennen im Raum),
  - die Beispiele der Toolbox: `unzip -p tikztool/examples.zip current_norm_vs_a/current_norm_vs_a.tex` und `wired_interface_multiple_ports/wired_interface_multiple_ports.tex`.
- **Aufbau einer Bilddatei** `figures/<abschnitt>_<inhalt>.tex`:
  1. ein Kopfkommentar mit dem, was gezeigt wird, der Stelle, an der das Bild eingebunden ist, und der numerischen Prüfung,
  2. `\tikzset{<name>/.pic={…}}`,
  3. `\begin{tikzpicture}\tdPrintFig[padding=1mm]{<name>}\end{tikzpicture}`.
- **Einbinden** mit `\begin{figure}[H] \centering \input{figures/…} \caption{…} \label{fig:…} \end{figure}`.
- Nur Schwarz und Grau, und nur die Stile der Toolbox:
  - Linienstile: `td/wide` (Umrisse), `td/medium` und `td/hidden` (gestrichelt), `td/narrow` (Hilfs- und Maßlinien), `td/fine` (Achsen und Gitter von Plots),
  - Befehle für Pfeile, Maße und Beschriftungen: `\tdAxis`, `\tdVector`, `\tdDim`, `\tdArc`, `\tdPlaneWave`, `\tdSphericalWave`, `\tdLabelLine`, `\tdLeader`.
- Sphären im Raum werden wie in `figures/setting.tex` als Kreis mit einem Äquator-Ellipsenbogen gezeichnet (vorne durchgezogen, hinten gestrichelt).
- Funktionsverläufe kommen aus exakten Formeln in `pgfplots` oder aus Werten, die mit `python3` berechnet werden (nur Standardbibliothek, numpy und scipy sind nicht installiert) und als Koordinaten eingebettet sind. Das Vorgehen steht im Kopfkommentar.

## E.3 Prüfen

- Die Geometrie und die Werte werden nachgerechnet, und das Ergebnis steht im Kopfkommentar.
- Das gerenderte Bild wird angesehen (`pdftoppm -r 150 -f <Seite> -l <Seite> -png build/thesis.pdf <Ziel>`):
  - keine Beschriftung überlappt eine Linie, einen Punkt oder eine andere Beschriftung,
  - alles ist lesbar,
  - das Bild ist nicht breiter als der Text.
- Im Bild stehen nur Symbole, die vor dem Bild definiert sind.
- Die Bildunterschrift besteht aus ganzen Sätzen. Sie beschreibt, was zu sehen ist, und verweist nur zurück.
- Das Bild steht mit `[H]` hinter dem Baustein, den es illustriert, und wird im nächsten Satz rückwärts erwähnt („Figure 2.3 illustrates …“).
- Bestehende Bilder werden genauso geprüft und angepasst, wenn sich der Text oder die Notation geändert hat.

## C.2 Zusätzliche Prüfpunkte (Raster und Bilder)

17. Steht jede Behauptung, die eine Begründung braucht, in einem Lemma, einem Satz, einem Korollar oder einer Bemerkung, und nicht im Fließtext?
18. Besteht der Text zwischen den Bausteinen nur aus Einleitung, Notation, Überleitungen, Erklärungen und Bildverweisen (D.2)?
19. Besteht die Diskussion aus Bemerkungen (D.3)?
20. Zeigt jeder Rückverweis auf einen nummerierten Baustein und keiner auf einen Abschnitt (D.5)?
21. Hat jeder komplizierte Sachverhalt ein erklärendes Bild (E.1), und ist jedes Bild nachgerechnet, angesehen und frei von Überlappungen (E.3)?
22. Gibt es dort, wo eine Definition abstrakt ist, ein Beispiel (`example`)?
