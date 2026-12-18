# The Welfare Effects of Partial Commitment under Forecast Errors

[Paper](../../papers/restrictions.pdf) · [LaTeX source](restrictions.tex) · [Technical derivation](SafeDeletions.md)

A person pays one point to block two alternatives. A ten-point saving occurs 40% of the time. The person forecasts a 10% risk of switching to a worse substitute at a cost of eighteen. The true risk is 40%. The resulting net benefits are 4 − 1.8 − 1 = 1.2 in the forecast and 4 − 7.2 − 1 = −4.2 in the constructed population.

The [example checker](safe_deletions.py) also tests single restrictions, comparisons with full commitment, bounded stakes and the five-option construction. Run with Python 3 and assertions enabled.

```sh
python3 -IBS safe_deletions.py
python3 -IBS sale_certificate.py
```

[PolicyPrices.lean](PolicyPrices.lean) formalizes the four-option exchange and a counting argument. [SaleMargins.lean](SaleMargins.lean) covers price and measurement inequalities. [TwoLevels.lean](TwoLevels.lean) covers a separation argument and a finite lottery conversion. The applications to utility laws, limiting arguments and complete menu-size theorems remain written proofs. [Recorded checks](safe_deletions.txt) include earlier formal output.

The result evaluates the buyer's welfare conditional on information at the time of purchase, inclusive of the fee. It concerns voluntary choice. It does not establish that imposing a restriction helps.
