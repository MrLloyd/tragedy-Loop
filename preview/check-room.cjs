const {chromium}=require('../.tools/preview/node_modules/playwright-core')
const {spawn}=require('child_process')
const assert=require('node:assert/strict')
const server=spawn('python',['-B','-m','preview.room'],{env:{...process.env,PYTHONUTF8:'1'}})
const links=[]
const timer=setTimeout(()=>server.kill(),45000)
async function main(){
 const browser=await chromium.launch({channel:'msedge'})
 try{
 const errors=[]
 const seats=await Promise.all(links.map(async link=>{
 const p=await browser.newPage()
 p.setDefaultTimeout(6500)
 p.on('pageerror',e=>{errors.push(e);console.error(e)})
 await p.goto(link)
 await p.waitForSelector('#mask',{state:'hidden'})
 return p
 }))
 const [j,a,b,c]=seats
 const base=links[0].split('#')[0]
 assert.equal((await fetch(base+'seat',{method:'POST'})).status,403)
 for(const [n,p] of seats.entries()){
 const r=await p.evaluate(async()=>({v:await ask({op:'view'}),cat:await ask({op:'catalog'})}))
 assert.deepEqual(Object.keys(r.v.view.private),[String(n===0?'J':n-1)])
 assert.equal(!!r.v.data.sec,n===0)
 assert.equal(!!r.cat.modules.FS.sample,n===0)
 assert.equal(await p.locator('#edit').count(),n===0?1:0)
 }
 async function until(p,fn,arg){
 for(let i=0;i<75;i++){
 if(await p.evaluate(fn,arg))return
 await p.waitForTimeout(100)
 }
 throw Error('超时 '+await p.locator('body').innerText())
 }
 const wait=(p,pc)=>until(p,pc=>v.pc===pc,pc)
 async function pick(p,i=0){
 await p.click('#options button[data-i="'+i+'"]')
 await p.click('#submit')
 }
 const before=await a.evaluate(()=>version)
 assert((await j.evaluate(()=>ask({op:'pick',index:0}))).error)
 assert((await a.evaluate(()=>ask({op:'start',data:{}}))).error)
 await pick(a);await wait(a,'商议')
 assert((await b.evaluate(async token=>{let res=await fetch('/seat',{method:'POST',headers:{Authorization:'Bearer '+auth},body:JSON.stringify({op:'pick',index:0,version:token})});return res.json()},before)).error)
 await pick(a);await wait(j,'轮初任意')
 await pick(j);await wait(j,'放置')
 assert.equal(await j.locator('.person').count(),4)
 assert.equal(await j.locator('.role').count(),4)
 for(const p of [j,a,b,c]){
 await wait(p,'放置')
 if(p!==j){
 assert.equal(await p.locator('.role').count(),0)
 assert.equal(await p.locator('.person').count(),4)
 assert(!(await p.evaluate(()=>JSON.stringify(v.stats))).includes('不安+1'))
 }
 await p.click('#submit')
 }
 await wait(j,'任意')
 const ability=await j.evaluate(()=>v.skills.findIndex(x=>x.direct===null))
 assert(ability>=0)
 const name=await j.evaluate(i=>v.skills[i].name,ability)
 assert.match(name,/职员 · 主谋 · 放置密谋|男学生 · 传谣人 · 放置不安/)
 assert.deepEqual(await j.evaluate(()=>v.options),[])
 const token=await j.evaluate(()=>version)
 await j.click('[data-i="'+ability+'"]')
 await j.waitForSelector('.step')
 assert.equal(token,await j.evaluate(()=>version))
 const targets=await j.evaluate(()=>v.options)
 assert(targets.length>0 && targets.every(x=>x && !x.includes(' / ')))
 await j.waitForTimeout(1400)
 assert(await j.locator('.step').isVisible())
 await j.click('.step button')
 await j.waitForSelector('[data-i="'+ability+'"]')
 await j.click('[data-i="'+ability+'"]')
 await j.waitForSelector('.step')
 await pick(j)
 await until(j,t=>version!==t,token)
 await j.click('header .primary')
 await j.selectOption('#module','LL')
 await until(j,()=>document.querySelector('#title').value==='LL')
 await j.click('#launch')
 await wait(a,'选队长')
 await pick(a)
 await Promise.all([a,b,c].map(p=>until(p,()=>Object.values(v.private).flat().some(x=>x[0]==='字母'))))
 const letters=await Promise.all([a,b,c].map(p=>p.evaluate(()=>v.private[me].find(x=>x[0]==='字母')[1])))
 assert.equal(new Set(letters).size,3)
 assert(!JSON.stringify(await j.evaluate(()=>ask({op:'view'}))).includes('字母'))
 assert.deepEqual(errors,[])
 console.log('四席鉴权、越权拒绝、过期输入、隐藏放牌、盘面、能力两步提交、LL 私牌隔离通过')
 }finally{await browser.close()}
}
require('readline').createInterface({input:server.stdout}).on('line',line=>{
 if(!line.includes('http://'))return
 links.push(line.split('  ').pop())
 if(links.length===4)main().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>{clearTimeout(timer);server.kill()})
})
server.stderr.pipe(process.stderr)