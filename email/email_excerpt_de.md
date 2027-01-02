# Auszug aus der E-Mail (Deutsch)

Ich studiere Mathematik an der Martin-Luther-Universität Halle-Wittenberg und habe mir über die Weihnachtszeit eigene Zahlenfolgen ausgedacht (mit ungefähr 1000 Folgengliedern) und wollte sehen, ob eine KI es schaffen könnte, die nächsten Folgenglieder und die Regel dahinter zu bestimmen. Ich schickte also zum Beispiel 999 Folgenglieder an meinen kleinen Bruder (der ChatGPT 6.3 Astra, einen Computer mit viel Arbeitsspeicher und zusätzlich mehrere Rechner in der Cloud nutzt).
Er konnte mir, zu meiner Überraschung, immer die korrekten Folgenglieder schicken und meistens auch die Regel.

Dann fragte ich eine KI, ob es eine Zahlenfolge mit ungefähr 1000 bekannten Gliedern gibt, bei der das Bestimmen des nächsten Gliedes ein offenes mathematisches Problem lösen würde. Dabei wurde die Folge der Anzahl der Isomorphietypen von Gruppen der Ordnung 2n vorgeschlagen (OEIS A000001 an den geraden Stellen). Ich hatte meinem Bruder also am 28. Dezember die ersten 1023 Glieder (bis Ordnung 2046) geschickt, und nach etwa 70 Minuten kam die Antwort für Ordnung 2048 zurück: 1.780.029.441.554.576

(aufgeschlüsselt nach unterer Exponent-2-Klasse: Klasse 1 und 11: 2; Klasse 2: 1.774.274.116.992.170; Klasse 3: 5.754.354.301.338; Klasse 4: 963.115.171; Klassen 5–10: 7.145.896).

Ich fragte meinen Bruder, ob er das Ergebnis in Lean 4 formalisieren und prüfen lassen kann und für Menschen lesbare Dokumente zur Erklärung erstellen kann.

Das hat einschließlich einer zweiten unabhängigen Prüfung mit nanoda (alle 302.904 Module, teilweise auch lean4lean) rund 40 Stunden gedauert.

Alle Unterlagen sind öffentlich unter folgendem Link abrufbar: https://github.com/2048g1780029441554576/groups-of-order-2048

Ich weiß nicht, wie Sie zu KI in der Mathematik stehen, und kenne mich selbst mit Gruppen nicht so gut aus. Ich dachte aber, dass es bestimmt Mathematiker gibt, die in den Dateien etwas Interessantes finden könnten – deshalb wollte ich Ihnen schreiben.
[...]

---

*Anmerkung (nachträglich ergänzt): In der verschickten E-Mail ist die Zwischensumme für die Klassen 5–10 um eins zu hoch, weil Klasse 11 doppelt gezählt wurde. Richtig ist 7.145.895. Die Gesamtzahl ist nicht betroffen.*
