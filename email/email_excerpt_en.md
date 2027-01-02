# Excerpt from the Email (English Translation)

I study mathematics at Martin Luther University Halle-Wittenberg and came up with my own number sequences over Christmas (with around 1,000 terms) to see whether an AI could determine the next terms and the rule behind them. For example, I sent 999 terms to my younger brother (who uses ChatGPT 6.3 Astra, a computer with a lot of RAM, and additional machines in the cloud).
To my surprise, he was always able to send me back the correct next terms and usually the rule as well.

Then I asked an AI whether there is a number sequence with roughly 1,000 known terms where determining the next term would solve an open problem in mathematics. The sequence of the number of isomorphism types of groups of order 2n was suggested (OEIS A000001 at even indices). So on December 28, I sent my brother the first 1,023 terms (up to order 2046), and after about 70 minutes the answer for order 2048 came back: 1,780,029,441,554,576

(broken down by lower exponent-2 class: classes 1 and 11: 2; class 2: 1,774,274,116,992,170; class 3: 5,754,354,301,338; class 4: 963,115,171; classes 5–10: 7,145,896).

I asked my brother if he could have the result formalized and checked in Lean 4 and create human-readable documents explaining it.

Including a second independent check with nanoda (all 302,904 modules, partly also lean4lean), that took around 40 hours.

All materials are publicly available at the following link: https://github.com/2048g1780029441554576/groups-of-order-2048

I don't know what your view on AI in mathematics is, and I am not very familiar with group theory myself. However, I thought there are surely mathematicians who might find something interesting in the files, which is why I wanted to write to you.
[...]

---

*Note (added later): In the email as sent, the subtotal for classes 5–10 is too high by one, because class 11 was counted twice. The correct value is 7,145,895. The total is not affected.*
