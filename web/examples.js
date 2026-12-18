"use strict";
const byId = id => document.getElementById(id);
const money = x => "$" + x.toFixed(2);
function updateBudget(){
  const k = +byId("wealth").value;
  byId("starting").textContent = money(k);
  byId("lo").textContent = "Spend " + money(1.04*k - 97.74894983015);
  byId("hi").textContent = "Spend " + money(1.04*k - 100);
  byId("winning").classList.toggle("win", k>100);
  byId("difference").textContent = k===100
    ? "A tie. At this starting balance the extra spending today exactly offsets the future benefit of leaving $100."
    : "Leaving $100 wins. Giving up $2.25 hurts less as your budget grows, and the future benefit stays the same.";
}
function updateSale(){
  const risk = +byId("risk").value, gain = (300 - 18*risk)/100;
  byId("chance").textContent=risk+"%";
  byId("net").textContent=(gain<0?"−":gain>0?"+":"")+Math.abs(gain).toFixed(2);
}
byId("wealth").oninput=updateBudget;
byId("risk").oninput=updateSale;
updateSale();
updateBudget();
if (location.hostname.endsWith(".github.io")) {
  const owner=location.hostname.split(".")[0], repo=location.pathname.split("/")[1];
  const base="https://github.com/"+owner+"/"+repo;
  for (const a of document.querySelectorAll("[data-source]")){
    const file=a.getAttribute("href");
    a.href=file==="README.md"?base:base+"/blob/main/"+file;
  }
}
const guarantee = [
  ["8 → 8 → 8 → 8 → 8","No reward is credible after the last deletion. The whole sequence unravels."],
  ["8 → 7 → 7 → 7 → 7","One reward is safe. After that, the next promise still lacks a reason to pay."],
  ["8 → 4 → 2 → 1 → 0","The final reward makes the earlier promises worth keeping."]
];
byId("help").onchange=()=>{
  const [path,reason]=guarantee[Number(byId("help").value)];
  byId("gamesLeft").textContent=path;
  byId("how").textContent=reason;
};
// Two mirrored valuations. At a tie the efficient benchmark coincides with the equal split.
function showAllocation() {
  const share = Number(byId("preferred").value) / 1000;
  const d = 2 * share - 1;
  const percentage = n => (100*n).toFixed(2) + "%";
  byId("day").textContent = (100*share).toFixed(1) + "%";
  byId("equalSplit").textContent = percentage(1/(1+d));
  byId("equalGains").textContent = percentage((1+d*d)/(1+d));
  byId("divisionNote").textContent = "Each percentage compares total value to the best possible allocation. Each person values the other day at " + (100*(1-share)).toFixed(1) + "%.";
}
// Theorem 1 in If Patience Has an End Date, for announced durations.
function firstCrossing(t) {
  if (t < 4) return [38,13,7,4][t];
  return t + (t<=10 ? 0 : t<=13 ? 1 : t<=18 ? 2 : t<=36 ? 3 : 4);
}
function showDuration() {
  const t = +byId("duration").value;
  const permanent = byId("always").checked;
  byId("duration").disabled = permanent;
  byId("durationText").textContent = permanent ? "Permanent" : t===0 ? "No change" : t===1 ? "1 decision" : t+" decisions";
  byId("arrival").textContent = permanent ? "Unreachable" : firstCrossing(t)+" decisions";
}
byId("preferred").oninput=showAllocation;
byId("duration").oninput=showDuration;
byId("always").onchange=showDuration;
showAllocation();
showDuration();
