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


// One fork in the task graph makes the prize response nonmonotone.
function prizeChoice() {
  const t = +byId("prizeAmount").value;
  const detour = t>=1320;
  const works = t >= (detour ? 1386 : 1206);
  byId("quote").textContent = money(t/10);
  byId("accepts").textContent = works ? "Finishes" : "Quits";
  byId("accepts").style.color=works ? "var(--jade)" : "#934020";
  document.querySelector(".strip").style.setProperty("--point",100*(t-1180)/270 + "%");
  byId("detour").textContent = detour ?
    "The costly detour is available. Starting the project requires at least $138.60." :
    "The detour is out of reach. The cheaper route requires at least $120.60.";
}
function dilemmaMemory() {
  const idx = +byId("patiencePoint").value;
  const count = [4,93,217,6][idx];
  const grid = byId("instructionGrid");
  grid.replaceChildren(...Array.from({length:count},()=>document.createElement("i")));
  byId("instructions").textContent = count;
  byId("memoryNote").textContent = idx===3 ?
    "At the critical value, cooperation can renew the same equal promise each round." :
    "Each square is one instruction for playing and responding to what happens next.";
}
function savingForecast() {
  const fixed = byId("deposit").value === "1";
  byId("expectedBalance").textContent = fixed ? "Above 5.58" : "Above 17⅓";
  byId("forecastNote").textContent = fixed ?
    "Putting aside 148.08 leaves about 154 tomorrow. This bound uses the paper’s condition on the value of deferred consumption." :
    "Putting aside 150.98 leaves about 154 tomorrow. The final balance falls more than 16 units short of the forecast.";
}
// H(x) is the renewal function for independent uniform increments.
function priceShare(n) {
  let h=0, fact=1;
  const x=n-1;
  for(let j=0; j<=x; ++j) {
    if(j>0) fact*=j;
    h += ((-1)**j) * ((x-j)**j) * Math.exp(x-j)/fact;
  }
  return 100*h/(1+h);
}
function displayPrices() {
  const n=+byId("priceCount").value, v=priceShare(n);
  byId("priceLabel").textContent=n;
  byId("revenueBar").style.width=v+"%";
  byId("revenue").textContent=v.toFixed(4)+"%";
  byId("marginal").textContent=n===1 ? "A single price guarantees half of optimal auction revenue." :
    "The extra price adds "+(v-priceShare(n-1)).toFixed(2)+" percentage points.";
}
function orderExample() {
  const i=+byId("selectionRule").value;
  byId("orderShare").textContent=["74.22%","84.17%","89.06%"][i];
  byId("orderNote").textContent=[
    "Accept the rare 256-unit offer and randomize on one-unit offers.",
    "Accept the rare 256-unit offer throughout. Take one-unit offers from offer 23 onward.",
    "Recalculate after each offer using the number of open places and the time left."
  ][i];
}
// Exact counts of self-avoiding walks in three dimensions through twelve steps.
const counts = [1, 6, 30, 150, 726, 3534, 16926, 81390, 387966, 1853886, 8809878, 41934150, 198842742];
const coefficients=[0, counts[1]];
for(let n=2;n<counts.length;n++) {
  let term=counts[n];
  for(let j=1;j<n;j++) term-=coefficients[j]*counts[n-j];
  coefficients.push(term);
}
function walkExample() {
  const n=+byId("walkLength").value;
  byId("stepCount").textContent=n;
  byId("coefficient").textContent=coefficients[n].toLocaleString("en-US",{signDisplay:"always"});
  byId("signs").replaceChildren(...coefficients.slice(2).map((value,i)=>{
    const mark=document.createElement("b");
    mark.textContent=value<0?"−":"+";
    if(i+2===n)mark.className="current";
    return mark;
  }));
}
for (const [id,fn] of Object.entries({prizeAmount:prizeChoice,patiencePoint:dilemmaMemory,deposit:savingForecast,priceCount:displayPrices,selectionRule:orderExample,walkLength:walkExample})) {
  byId(id).addEventListener(byId(id).tagName==="SELECT"?"change":"input",fn);
  fn();
}
