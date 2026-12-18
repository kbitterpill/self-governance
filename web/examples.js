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

// Stage payoffs and the probability of the barred public signal, Table 1 of the game.
function showSignals() {
  const [a,b,s]=[[5,9,40],[0,-3,50],[8,-3,41],[-5,1,1]][+byId("stagePair").value];
  byId("stagePay").textContent="("+a+", "+b+")";
  byId("stageSignal").textContent=s+"%";
}
// Fixed and adaptive probabilities of missing the best candidate.
// From small.txt and the ten-employer calculation in extremes.txt.
const hiringRisks = {
  2:[0.40934061,0.40851830],3:[0.28520055,0.27982302],
  8:[0.10562971,0.08576029],10:[0.08456823719,0.06426266462],
  16:[0.05346165,0.03519030],64:[0.01423603,0.00662187],
  256:[0.00373976,0.00142454],1024:[0.00095930,0.00032998],
  4096:[0.00024252,0.00007938],16384:[0.00006089,0.00001946]
};
function showHiring() {
  const k=+byId("firmCount").value;
  const [a,b]=hiringRisks[k];
  const digits=k<256?2:k<1024?3:4;
  const pct=x=>(100*x).toFixed(digits);
  byId("fixedMiss").textContent=pct(a)+"%";
  byId("newsMiss").textContent=pct(b)+"%";
  byId("missChange").textContent="A drop of "+pct(a-b)+" percentage points, or "+(100*(1-b/a)).toFixed(1)+"% of the original risk.";
}
function showTiming() {
  const p=+byId("exceptionSlot").value;
  const v=[226,224,225,225,222,222,222][p];
  byId("timingValue").textContent=String(v/16);
  byId("timingNote").textContent=p===0?
    "After a 1, reject it and inspect the exception next. After a 5, accept it and wait one more offer." :
    "The best fixed positions are second and third. Try deciding after the first offer.";
}
function showVertices() {
  const d=+byId("arrayDimension").value, q=+byId("arrayDenominator").value;
  byId("dimLabel").textContent=d;
  byId("denLabel").textContent=q;
  byId("limitedRate").textContent=Math.min(d,q);
  byId("fullRate").textContent=d;
}
const pairs=[[1,0,1,0],[1,0,1,0],[0,1,2,0],[0,2,1,0],[2,1,1,2],
  [3,1,1,0],[2,3,2,0],[4,0,2,0],[4,3,1,2],[0,4,1,0]];
function layerCounts(n){
  const totals=Array(15).fill(0);
  pairs.forEach(([a,b,u,v],i)=>{
    if(i<n)[a,b]=[b,a];
    ++totals[3*a+u];++totals[3*b+v];
  });
  return totals;
}
function showMargins(){
  const n=+byId("layerCount").value;
  byId("layerShow").textContent=n+" of 10";
  const baseline=layerCounts(0);
  let errors=0;
  byId("marginGrid").replaceChildren(...layerCounts(n).map((x,i)=>{
    const box=document.createElement("span");
    box.textContent=x;
    box.title="Required total: "+baseline[i];
    if(x!==baseline[i]){box.className="different";errors++;}
    return box;
  }));
  byId("marginResult").textContent=errors ? errors+" totals differ" : "All totals match";
}
function showTable(){
  const [b,c,m]=[[16,21,90],[224,294,1260],[416,546,2340],[608,798,3420]][byId("forcedValue").selectedIndex];
  byId("tableSize").textContent="3 × "+b+" × "+c;
  byId("tableCells").textContent=m.toLocaleString("en-US");
}
for(const [id,fn] of Object.entries({stagePair:showSignals,firmCount:showHiring,exceptionSlot:showTiming,arrayDimension:showVertices,arrayDenominator:showVertices,layerCount:showMargins,forcedValue:showTable})){
  const el=byId(id);
  el.addEventListener(el.tagName==="SELECT"?"change":"input",fn);
  fn();
}

// The Price of Self-Control, Theorem 2. Integer tenths preserve the thresholds.
function taskCosts() {
  const t = Math.round(10 * Number(byId("stake").value));
  const cost = t < 64 ? Infinity : t <= 80 ? 6 - t / 20 : Math.max(1, 3 - t / 80);
  byId("stakeValue").textContent = (t / 10).toFixed(1);
  byId("exclusiveCell").classList.toggle("win", t < 80);
  byId("independentCell").classList.toggle("win", t > 80);
  const costLabel = Number.isFinite(cost) ? cost.toFixed(4).replace(/0{1,2}$/, "") : "Infeasible";
  byId("independentCost").textContent = costLabel;
  byId("stakeExplain").textContent = t < 64
    ? "Independent flags cannot deter both lapses at this stake. Exclusive flags can."
    : t < 80 ? "Exclusive flags cost less. With independent flags, the loss after a single warning must still be large."
    : t === 80 ? "Both rules cost two units. Above this point, independent flags cost less."
    : t < 160 ? "Independent flags cost less. A larger loss after two warnings allows a smaller loss after one."
    : "A loss only when both flags appear now enforces both tasks for the price of one.";
}

// Exact enumeration in evidence/count/lattice.py.
const strictCounts = [1, 8, 56, 392, 2696, 18584, 127160, 871256, 5946200, 40613816];
function countPaths() {
  const n = Number(byId("walkFour").value);
  const valid = strictCounts[n];
  const total = 8 ** n;
  byId("fourLength").textContent = n;
  byId("strictTotal").textContent = valid.toLocaleString("en-US");
  byId("pathTotal").textContent = total.toLocaleString("en-US");
  byId("countExplain").textContent = n === 1 ? "There are eight possible first steps. All eight are self-avoiding."
    : (100 * valid / total).toFixed(2) + "% of all paths avoid revisiting a site. This comparison uses all eight possible directions at each step.";
}

// The lower bound on one band of lengths is a constant times N^(2 - d/2).
function bubbleBand() {
  const d = Number(byId("bubbleDim").value);
  byId("dimensionValue").textContent = d;
  byId("bubbleScale").textContent = ["", "8", "4", "2", "1", "½", "¼", "⅛"][d] + "×";
  byId("bubbleExplain").textContent = d === 4
    ? "Every band contributes at least the same positive amount. Summing over disjoint bands forces the bubble to diverge."
    : d < 4 ? "The lower bound grows with the length. A finite bubble is impossible."
    : "The lower bounds now form a convergent geometric series. This argument allows a finite bubble.";
}

for (const [id, update] of [["stake", taskCosts], ["walkFour", countPaths], ["bubbleDim", bubbleBand]]) {
  byId(id).addEventListener("input", update);
  update();
}

const questions = byId("questions");
function showQuestions() {
  if (location.hash === "#questions") questions.open = true;
}
document.querySelector('.all-questions').addEventListener("click", () => {questions.open = true;});
window.addEventListener("hashchange", showQuestions);
showQuestions();

// Increasing wealth, in the order certified in evidence/ranges/ten-ranges.txt.
// Each height is the normalized gain from a withdrawal, rounded to 3 decimals.
const lapseGain = [0.966,-0.759,0.971,-0.759,0.971,-0.759,0.971,-0.756,0.960,-0.774,0.976,-0.836,1.115,-1.087,1.301,-0.750,1.293,-0.757,1.128,-0.558,0.687];
const marks = lapseGain.map((value,index) => {
  const mark = document.createElement("span");
  mark.className = value < 0 ? "allows" : "declines";
  mark.style.height = Math.abs(value) * 32 + "%";
  mark.addEventListener("click", () => {
    byId("rangeIndex").value = index + 1;
    rangeExample();
  });
  byId("rangePoints").append(mark);
  return mark;
});
function rangeExample() {
  const i = Number(byId("rangeIndex").value) - 1;
  const gain = lapseGain[i];
  marks.forEach((m,j) => m.classList.toggle("chosen",i === j));
  byId("balanceRank").textContent = (i + 1) + " of " + marks.length;
  byId("rangeResult").textContent = gain < 0 ? "Saving is possible" : "Every equilibrium requires a decline";
  byId("rangeDetail").textContent = "Normalized gain from a withdrawal: " + (gain < 0 ? "−" : "+") + Math.abs(gain).toFixed(3) +
    (gain < 0 ? ". The saver can raise the balance and then hold it steady." : ". The incentive to withdraw defeats every plan to maintain or raise the balance.");
}
byId("rangeIndex").addEventListener("input", rangeExample);
rangeExample();
