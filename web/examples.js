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
